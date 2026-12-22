import Langlands.Endoscopy.CoTempered.TerminalComparison
import Langlands.Representation.Schur.CountableDimensionProof

/-! # The commutation test for transport across two components -/

noncomputable section
set_option maxHeartbeats 1500000
open CategoryTheory
universe g r s r' s' h j

namespace Langlands.Aubert.Twisted.IndexTwo
variable {G : Type g} [Group G] {H : Subgroup G} (D : IndexTwo H)
    {U : Type s} [AddCommGroup U] [Module ℂ U]
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {U' : Type s'} [AddCommGroup U'] [Module ℂ U']
    {V' : Type r'} [AddCommGroup V'] [Module ℂ V']
    {τ : Representation ℂ G U} {ρ : Representation ℂ G V}
    {τ' : Representation ℂ G U'} {ρ' : Representation ℂ G V'}
    (e : Representation.Equiv (τ.comp H.subtype) (ρ.comp H.subtype))
    (e' : Representation.Equiv (τ'.comp H.subtype) (ρ'.comp H.subtype))

private theorem on_subgroup (k : H) (x : U) : e (τ k x) = ρ k (e x) :=
  Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap k x

/-- Product of the actual outside involution on the target and the one
transported from the source by a connected comparison. -/
def discrepancy : Representation.IntertwiningMap (ρ.comp H.subtype) (ρ.comp H.subtype) where
  toLinearMap := ρ D.ε ∘ₗ e.toLinearEquiv.toLinearMap ∘ₗ τ D.ε ∘ₗ e.symm.toLinearEquiv.toLinearMap
  isIntertwining' k := by
    apply LinearMap.ext
    intro y
    change ρ D.ε (e (τ D.ε (e.symm (ρ k y)))) = ρ k (ρ D.ε (e (τ D.ε (e.symm y))))
    rw [on_subgroup e.symm, D.restrict_epsilon, on_subgroup e, D.restrict_epsilon,
      D.conjugation_conjugation]

theorem discrepancy_apply (x : U) : D.discrepancy e (e x) = ρ D.ε (e (τ D.ε x)) := by
  change ρ D.ε (e (τ D.ε (e.symm (e x)))) = _
  rw [Representation.Equiv.symm_apply_apply]

/-- A common quotient character gives a scalar discrepancy. -/
theorem discrepancy_scalar (z : ℂ) (hz : ∀ x, e (τ D.ε x) = z • ρ D.ε (e x)) (y : V) :
    D.discrepancy e y = z • y := by
  obtain ⟨x,rfl⟩ := e.surjective y
  change D.discrepancy e (e x) = z • e x
  rw [D.discrepancy_apply, hz, map_smul, D.epsilon_epsilon]

/-- Conjugate a full map through two connected comparisons. -/
def connectedMap (f : τ.IntertwiningMap τ') :
    Representation.IntertwiningMap (ρ.comp H.subtype) (ρ'.comp H.subtype) :=
  e'.toIntertwiningMap.comp
    ((show Representation.IntertwiningMap (τ.comp H.subtype) (τ'.comp H.subtype) from
      ⟨f.toLinearMap, fun k => f.isIntertwining' k.val⟩).comp e.symm.toIntertwiningMap)

theorem connectedMap_apply (f : τ.IntertwiningMap τ') (x : U) :
    connectedMap e e' f (e x) = e' (f x) := by
  change e' (f (e.symm (e x))) = _
  rw [Representation.Equiv.symm_apply_apply]

/-- The exact obstruction for an arbitrary map, allowing distinct source
and target comparisons and arbitrary action on the connected constituents. -/
theorem connectedMap_full_iff (f : τ.IntertwiningMap τ') :
    (∃ b : ρ.IntertwiningMap ρ', ∀ y, connectedMap e e' f y = b y) ↔
    ∀ y, connectedMap e e' f (D.discrepancy e y) = D.discrepancy e' (connectedMap e e' f y) := by
  let a := connectedMap e e' f
  have sq (x : U) : D.discrepancy e' (a (e x)) = ρ' D.ε (a (e (τ D.ε x))) := by
    dsimp only [a]
    rw [connectedMap_apply, D.discrepancy_apply, connectedMap_apply,
      Representation.IntertwiningMap.isIntertwining _ _ f]
  constructor
  · rintro ⟨b,hb⟩ y
    obtain ⟨x,rfl⟩ := e.surjective y
    change a (D.discrepancy e (e x)) = D.discrepancy e' (a (e x))
    rw [D.discrepancy_apply, sq]
    exact (hb _).trans ((Representation.IntertwiningMap.isIntertwining _ _ b D.ε _).trans
      (congrArg (ρ' D.ε) (hb _).symm))
  · intro h
    refine ⟨⟨a.toLinearMap, fun g => LinearMap.ext ?_⟩, fun _ => rfl⟩
    apply D.intertwines_of_component (ρ := ρ) (σ := ρ') a.toLinearMap _ _ g
    · exact fun k x => Representation.IntertwiningMap.isIntertwining _ _ a k x
    · intro y
      obtain ⟨x,rfl⟩ := e.surjective y
      have t : a (D.discrepancy e (e (τ D.ε x))) = D.discrepancy e' (a (e (τ D.ε x))) := h _
      rwa [D.discrepancy_apply, sq, D.epsilon_epsilon] at t

end Langlands.Aubert.Twisted.IndexTwo

namespace Langlands.Endoscopy
open Langlands.Endoscopy.Classification Aubert.Twisted

namespace Classification.Summands
variable {H : Type g} [Group H] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ H V} {J : Type j} [Fintype J] {U : J → Type s}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] {τ : ∀ i, Representation ℂ H (U i)}
    (S : Summands ρ τ) (irr : ∀ i, (τ i).IsIrreducible)
    (distinct : ∀ i k, Nonempty ((τ i).Equiv (τ k)) → i = k)
    (count : ∀ i, Module.rank ℂ (U i) ≤ Cardinal.aleph0)

include irr distinct count in
theorem scalar_on_part (f : ρ.IntertwiningMap ρ) (i : J) :
    ∃ c : ℂ, ∀ x, f (S.inc i x) = c • S.inc i x := by
  let u := f.comp (S.inc i)
  obtain ⟨c,hc,-⟩ := countableDimensionalSchur (τ i) (count i) (irr i) ((S.proj i).comp u)
  refine ⟨c, fun x => ?_⟩
  have h := S.total (u x)
  rw [Finset.sum_eq_single i] at h
  · have eq : S.proj i (u x) = c • x := DFunLike.congr_fun hc x
    rw [eq, map_smul] at h
    exact h.symm
  · intro k _ hk
    let := irr i
    let := irr k
    have z := (Representation.IsIrreducible.bijective_or_eq_zero ((S.proj k).comp u)).resolve_left
      (fun hb => hk (distinct i k ⟨((S.proj k).comp u).ofBijective hb⟩).symm)
    exact (congrArg (S.inc k) (DFunLike.congr_fun z x)).trans (map_zero _)
  · simp

include S irr distinct count in
theorem commuting_of_distinct (a b : ρ.IntertwiningMap ρ) (x : V) : a (b x) = b (a x) := by
  rw [← S.total x, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨c,hc⟩ := S.scalar_on_part irr distinct count a i
  obtain ⟨d,hd⟩ := S.scalar_on_part irr distinct count b i
  rw [hd, map_smul, hc, map_smul, hd, smul_smul, smul_smul, mul_comm]

end Classification.Summands

namespace CoTempered.AubertModel.TerminalComparison
open Aubert.Twisted.IndexTwo
variable {G : Type g} [Group G] [TopologicalSpace G]
    {V W : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {A : ρ.IntertwiningMap ρ}
    {σ : Representation ℂ G W} {R : σ.IntertwiningMap σ}
    {M : AubertModel.{g,r,h} ρ A σ R} {hs : IsSmooth σ}
    {F : SmoothRep.{0,g,r} ℂ G ⥤ SmoothRep.{0,g,s} ℂ G}
    (L : M.TerminalComparison hs F) {K : Subgroup G} (D : IndexTwo K)
    (range : K ≤ M.restrict.range)

local notation "X" => F.obj (SmoothRep.of σ hs)

/-- View the same comparison on the index-two subgroup. -/
def onComponent : Representation.Equiv ((X).representation.comp K.subtype) (ρ.comp K.subtype) where
  toLinearEquiv := L.comparison.toLinearEquiv
  isIntertwining' k := by
    apply LinearMap.ext
    intro x
    change L.comparison ((X).representation k x) = ρ k (L.comparison x)
    obtain ⟨g,hg⟩ := range k.property
    rw [← hg]
    exact Representation.IntertwiningMap.isIntertwining _ _ L.comparison.toIntertwiningMap g x

theorem fullEndomorphisms_iff :
    M.FullEndomorphisms ↔ M.Q.IsStableUnderRetracts ∧
    ∀ f : σ.IntertwiningMap σ,
      let e := L.onComponent range
      let a := connectedMap e e (image (F := F) (hs := hs) f)
      ∀ y, a (D.discrepancy e y) = D.discrepancy e (a y) := by
  apply and_congr_right
  intro _
  apply forall_congr'
  intro f
  let e := L.onComponent range
  let a := image (F := F) (hs := hs) f
  rw [← D.connectedMap_full_iff e e a]
  have eq (y : V) : connectedMap e e a y = SmoothRep.hom (dualMap M.D M.ι M.ι
      (restrictHom M.Q M.restrict M.temperedSmooth M.temperedMem M.temperedSmooth
        M.temperedMem f)).hom y := by
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (connectedMap_apply e e a x).trans (L.square f x)
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k, fun y => ?_⟩
    rw [eq, hk]
    rfl
  · rintro ⟨k,hk⟩
    refine ⟨k, ?_⟩
    apply M.Q.hom_ext
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply DFunLike.ext
    intro y
    exact (eq y).symm.trans (hk y)

include L D range in
theorem fullEndomorphisms_of_commuting (stable : M.Q.IsStableUnderRetracts)
    (comm : ∀ (a b : Representation.IntertwiningMap (ρ.comp K.subtype) (ρ.comp K.subtype)) y,
      a (b y) = b (a y)) : M.FullEndomorphisms :=
  (L.fullEndomorphisms_iff D range).mpr ⟨stable, fun _ => comm _ _⟩

include L D range in
/-- A multiplicity-free splitting on the connected group suffices, even
if no common sign has been calculated for the comparison. -/
theorem fullEndomorphisms_of_distinct (stable : M.Q.IsStableUnderRetracts)
    {J : Type j} [Fintype J] {U : J → Type s'}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] {τ : ∀ i, Representation ℂ K (U i)}
    (S : Summands (ρ.comp K.subtype) τ) (irr : ∀ i, (τ i).IsIrreducible)
    (distinct : ∀ i k, Nonempty ((τ i).Equiv (τ k)) → i = k)
    (count : ∀ i, Module.rank ℂ (U i) ≤ Cardinal.aleph0) : M.FullEndomorphisms :=
  L.fullEndomorphisms_of_commuting D range stable (S.commuting_of_distinct irr distinct count)

end CoTempered.AubertModel.TerminalComparison
end Langlands.Endoscopy
