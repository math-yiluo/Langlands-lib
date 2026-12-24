import Langlands.Endoscopy.Classification.ComponentSystem
import Langlands.Endoscopy.Classification.ProperInduction

/-! # Tempered packet members at a proper Levi -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory

universe u v w i g r o a

/-- The endpoint convention excludes a proper Levi in either orthogonal plane. -/
theorem Index.ProperLevi.degree_gt_two {Q : Type*} {G : Index Q} (M : G.ProperLevi)
    (two : G.kind.index = 2) : 2 < G.degree := by
  have same : G.kind = M.residual.kind := by
    have h := M.same
    generalize M.residual = H at h ⊢
    cases G <;> cases H <;> first | rfl | contradiction
  rw [same] at two
  have pos : 0 < M.blocks.sum := List.sum_pos M.blocks M.positive M.nonempty
  have bal := M.balance
  by_contra! small
  have zero : M.residual.degree = 0 := by omega
  have plane : M.residual = Index.splitEven 0 := by
    generalize M.residual = H at zero two ⊢
    cases H with
    | evenO n η valid =>
      change 2 * n = 0 at zero
      have hn : n = 0 := by omega
      have he := valid hn
      subst n η
      rfl
    | _ => exact absurd two (by decide : (1 : ℕ) ≠ 2)
  apply M.boundary plane
  have one : M.blocks.sum = 1 := by omega
  have hpos := M.positive
  cases h : M.blocks with
  | nil => exact (M.nonempty h).elim
  | cons a l =>
    rw [h, List.sum_cons] at one
    have ha := hpos a (by rw [h]; simp)
    exact congrArg some (show a = 1 by omega)

namespace LocalGroup
variable (H : LocalGroup.{g}) {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The ordinary analytic condition on a representation before splitting. -/
def TemperedRepresentation (ρ : Representation ℂ H.X V) : Prop :=
  letI := borel (H.X ⧸ Subgroup.center H.X)
  haveI : BorelSpace (H.X ⧸ Subgroup.center H.X) := ⟨rfl⟩
  IsTemperedModCenter ρ Measure.haar

/-- Pull a smooth functional back along the projection onto a packet label. -/
theorem tempered_of_summand {ρ : Representation ℂ H.X V}
    {J : Type*} [Fintype J] {label : J → H.Irr.{g,r}}
    (S : Summands ρ (fun j => (H.model (label j)).representation))
    (ht : H.TemperedRepresentation ρ) (j : J) : H.Tempered (label j) := by
  let := borel (H.X ⧸ Subgroup.center H.X)
  have : BorelSpace (H.X ⧸ Subgroup.center H.X) := ⟨rfl⟩
  obtain ⟨_, χ, hχ⟩ := ht
  let ξ : UnitaryCentralCharacter (H.model (label j)).representation :=
    { character := χ.character
      isOpen_ker := χ.isOpen_ker
      norm_eq_one := χ.norm_eq_one
      acts := fun z v => by
        have hinj : Function.LeftInverse (S.proj j) (S.inc j) := S.retract j
        apply hinj.injective
        rw [(S.inc j).isIntertwining, χ.acts, map_smul] }
  refine ⟨(label j).property, ξ, ?_⟩
  intro ℓ v ε hε
  have eq : ξ.coefficientNorm ℓ v = χ.coefficientNorm (contragredientMap (S.proj j) ℓ) (S.inc j v) := by
    funext x
    induction x using Quotient.inductionOn with
    | _ t =>
      change ‖ℓ.val ((H.model (label j)).representation t v)‖ = ‖ℓ.val (S.proj j (ρ t (S.inc j v)))‖
      rw [← (S.inc j).isIntertwining, S.retract]
  rw [eq]
  exact hχ _ _ ε hε

end LocalGroup

namespace PacketTable.ProperInduction
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (p : B.ProperInduction x)

include p in
theorem not_abelian_index_two (bound : (B.group x).AbelianIndexTwo → x.G.degree ≤ 2) :
    ¬ (B.group x).AbelianIndexTwo := by
  intro hab
  have pos : 0 < (B.index (B.P x).group).degree := by
    rw [B.group_eq]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) p.smaller
  have two := (B.components (B.P x).group pos).symm.trans hab.1
  rw [B.kind, B.group_eq] at two
  exact (not_le.mpr (p.levi.degree_gt_two two)) (bound hab)

theorem tempered_factors (hp : B.Presents x) (hr : B.Presents p.residual)
    (ht : x.G.Tempered x.ψ) :
    p.residual.G.Tempered p.residual.ψ ∧ ∀ j, B.C.arthurDim (p.gl j) = 1 := by
  constructor
  · apply hr.2.mpr
    intro b hb
    apply hp.2.mp ht
    rw [p.blocks]
    simp [hb]
  · intro j
    apply hp.2.mp ht
    rw [p.blocks]
    simp

variable (T : B.GeneralLinear) (P : ParabolicModel (B.group x).X (p.Levi T))

/-- Preservation for the constituent of the residual packet. The residual
criterion allows a torus of index two. The induction is tested modulo its center. -/
def PreservesComponent : Prop :=
  (∀ j, B.C.arthurDim (p.gl j) = 1) → ∀ c : p.Class,
    (B.group p.residual).ComponentTempered c.val →
    (B.group x).TemperedRepresentation (p.ind T P c)

/-- Apply the ordinary coefficient estimate to every marked summand,
including repeated residual occurrences. -/
theorem tempered_members {N : p.Counts} (hp : B.Presents x) (hr : B.Presents p.residual)
    (ht : x.G.Tempered x.ψ) (res : B.ComponentTemperedMembers p.residual)
    (preserve : p.PreservesComponent T P)
    (S : ∀ c : p.Class, Summands (p.ind T P c) (fun b : N.Summand c.val =>
      ((B.group x).model (N.label c.val b)).representation)) : B.TemperedMembers x := by
  intro j
  obtain ⟨⟨k,b⟩, rfl⟩ := N.matchOcc.surjective j
  rw [N.preserves]
  let c := (B.packet p.residual).toSupport k
  exact (B.group x).tempered_of_summand (label := N.label c.val) (S c)
    (preserve (p.tempered_factors hp hr ht).2 c (res k)) b

end PacketTable.ProperInduction

namespace LocalSystem
variable {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    {C : Comparisons W} {G : Index (Quadratic W)} {K : Option (Quadratic W)}

theorem component_smaller (below : (L.componentClaims C).Below G)
    (y : Key K) (hy : y.G.Smaller G) (ht : y.G.Tempered y.ψ) :
    L.Relations y.G y.ψ ∧ ((L.table K).packet y).MultiplicityFree ∧
      (L.table K).ComponentTemperedMembers y := by
  obtain ⟨H,rfl,φ⟩ := y
  exact (below H hy).2.1 φ ht

theorem proper_tempered (below : (L.componentClaims C).Below G) {φ : G.Param}
    (ht : G.Tempered φ) (p : (L.table G.extension).ProperInduction (G.key φ))
    (T : (L.table G.extension).GeneralLinear)
    (P : ParabolicModel ((L.table G.extension).group (G.key φ)).X (p.Levi T))
    (preserve : p.PreservesComponent T P) {N : p.Counts} (real : p.Realizes T P N) :
    (L.table G.extension).TemperedMembers (G.key φ) := by
  have h := (p.tempered_factors (L.presents _ _) (L.presents _ _) ht).1
  have res := (L.component_smaller below p.residual p.smaller h).2.2
  obtain ⟨S⟩ := real.1
  exact p.tempered_members T P (N := N) (L.presents _ _) (L.presents _ _) ht res preserve S

end LocalSystem
end Langlands.Endoscopy.Classification
