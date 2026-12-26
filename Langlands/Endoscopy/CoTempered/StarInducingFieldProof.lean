import Langlands.Endoscopy.CoTempered.StarInducingField
import Langlands.Endoscopy.CoTempered.StarFieldProof
import Langlands.Endoscopy.Classification.LocalAubertDiagonal
import Langlands.Endoscopy.Parameter.CompleteReducibilityProof
import Langlands.Endoscopy.Parameter.ConjugateDualityPairing
import Langlands.Weil.Representation.OperationClosureProof
import Langlands.Weil.Representation.IsomorphismInvarianceProof
import Langlands.Representation.Category.SubrepresentationRange

/-! # Constructing the fixed-field inducing parameters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MainDiagram
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open NonabelianSystem.DeligneHenniart Langlands.FiniteRepresentation GlobalGL Matrix
universe u g r i o t v k

namespace StarFieldModels
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V} (M : StarFieldModels P B)

private theorem inducing_ground (G : Index (Quadratic V)) : Topology.IsInducing (ground G) := by
  cases G with
  | unitary _ _ => exact Topology.IsInducing.subtypeVal
  | _ => exact Topology.IsInducing.id

/-- The common field comparison is automatically a topological isomorphism. -/
def move (x : Key K) : x.G.Weil ≃ₜ* ↥(weilSubgroup P.F P.E) := by
  let f := M.models.weil x.G x.field_eq
  refine { f with continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun w => (M.models.weil x.G x.field_eq w).val)
    simp only [M.agrees]
    exact P.base.continuous.comp (inducing_ground x.G).continuous
  · apply (inducing_ground x.G).continuous_iff.mpr
    have h : ground x.G ∘ f.symm = P.base.symm ∘ Subtype.val := by
      funext w
      apply P.base.injective
      change P.base (ground x.G (f.symm w)) = P.base (P.base.symm w.val)
      rw [← M.agrees x, P.base.apply_symm_apply]
      exact congrArg Subtype.val (f.apply_symm_apply w)
    change Continuous (ground x.G ∘ f.symm)
    rw [h]
    exact P.base.symm.continuous.comp continuous_subtype_val

theorem simple_rep (A : PacketCoordinates B) (b : B.C.Block) :
    (matrixObject (M.rep b).val).IsIrreducible := by
  let f := ((M.models.weil A.base.G A.base.field_eq).prodCongr (MulEquiv.refl SL₂)).prodCongr
    (MulEquiv.refl SL₂)
  apply (isIrreducible_restrict_iff f.toMonoidHom f.surjective _).mp
  obtain ⟨L,hL⟩ := M.models.compare A.base.G A.base.field_eq b
  let R := (matrixObject (B.block A.base.G A.base.field_eq b).val).representation
  let S := (matrixObject (M.rep b).val).representation.comp f.toMonoidHom
  have e : Nonempty (R.Equiv S) := by
    refine ⟨Representation.Equiv.mk L ?_⟩
    rintro ⟨⟨w,d⟩,a⟩
    apply LinearMap.ext
    intro z
    change L (R ((w,d),a) z) = toLin' ((M.rep b).val ((M.models.weil A.base.G A.base.field_eq w,d),a)).val (L z)
    rw [hL w d a]
    change L (R ((w,d),a) z) = L (R ((w,d),a) (L.symm (L z)))
    exact congrArg (fun y => L (R ((w,d),a) y)) (L.symm_apply_apply z).symm
  exact (Langlands.Weil.IsomorphismInvariance.irreducible_iff e.some).mp (A.simple b)

private theorem of_trace {Γ : Type u} [Group Γ] {n : ℕ} (D : ConjugationData Γ)
    (ρ : Γ →* ComplexGL n) (hs : (matrixObject ρ).representation.IsSemisimpleRepresentation)
    (h : ∀ z, trace (ρ z).val = trace (ρ ((D.c z)⁻¹)).val) : IsConjugateSelfDual D ρ := by
  let R : Representation ℂ Γ (Fin n → ℂ) := (matrixObject ρ).representation
  let S : Representation ℂ Γ (Fin n → ℂ) := R.comp D.c.toMonoidHom
  have hS : S.IsSemisimpleRepresentation := by
    apply (Langlands.Weil.FiniteIndexRestrictionSemisimplicity.isSemisimpleRepresentation_iff_of_range_eq
      R _ ?_).mp hs
    change Set.range R = Set.range (R ∘ D.c)
    rw [Set.range_comp, D.c.surjective.range_eq, Set.image_univ]
  have hchar : S.character = R.dual.character := by
    funext z
    rw [Representation.char_dual]
    change LinearMap.trace ℂ _ (toLin' (ρ (D.c z)).val) = LinearMap.trace ℂ _ (toLin' (ρ z⁻¹).val)
    rw [trace_toLin'_eq, trace_toLin'_eq, h z⁻¹, map_inv D.c, inv_inv]
  obtain ⟨e⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq
    hS ((Langlands.Weil.OperationClosure.semisimple_dual_iff R).mpr hs) hchar
  let T : LinearMap.BilinForm ℂ (Fin n → ℂ) := e.toLinearEquiv.toLinearMap
  apply (conjugateDualityPairing _ _ _ _).mpr
  refine ⟨T, (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot (B := T)).mpr
    (LinearMap.ker_eq_bot.mpr e.toLinearEquiv.injective), ?_⟩
  intro z x y
  change T (S z x) (R z y) = T x y
  have he : T (S z x) = R.dual z (T x) := LinearMap.congr_fun (e.isIntertwining' z) x
  rw [he]
  change T x (R z⁻¹ (R z y)) = T x y
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem dual_rep (C : BlockParameters B P.lift) (he : C.rep = M.rep)
    (b : B.C.Block) (hb : B.C.dualConj b = b) :
    IsConjugateSelfDual (match P.lift with
      | none => ConjugationData.untwisted _
      | some s => s.aData) (M.rep b).val := by
  apply of_trace _ _ ((completeReducibility P.F P.E _).2 _)
  rintro ⟨⟨w,d⟩,a⟩
  have hd := C.dual b w d a
  rw [he, hb] at hd
  convert hd using 1
  cases P.lift <;> rfl

private theorem reindex {W : Type u} [Group W] [TopologicalSpace W] {m n : ℕ+}
    (δ : LRep nonarchimedean W m) (G : ARep nonarchimedean W (m.val * n.val))
    (D : ConjugationData (ASource nonarchimedean W)) (ht : TensorFormula m n δ G.val)
    (hs : (matrixObject G.val).IsIrreducible) (hd : IsConjugateSelfDual D G.val)
    (m' : ℕ+) (e : m' = m) :
    ∃ (δ' : LRep nonarchimedean W m') (G' : ARep nonarchimedean W (m'.val * n.val)),
      HEq δ' δ ∧ HEq G' G ∧ TensorFormula m' n δ' G'.val ∧
      (matrixObject G'.val).IsIrreducible ∧ IsConjugateSelfDual D G'.val ∧
      (∀ z, trace (G.val z).val = trace (G'.val z).val) ∧
      ∀ z i j, (δ'.val z).val i j = (δ.val z).val (Fin.cast (congrArg PNat.val e) i)
        (Fin.cast (congrArg PNat.val e) j) := by
  subst m'
  exact ⟨δ,G,HEq.rfl,HEq.rfl,ht,hs,hd,fun _ => rfl,fun _ _ _ => rfl⟩

private theorem index_one (m : ℕ+) (e : m * 1 = m) (i : Fin m) (j : Fin (1 : ℕ+)) :
    Fin.cast (congrArg PNat.val e) (finProdFinEquiv (i,j)) = i := by
  have hj : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
  apply Fin.ext
  change j.val + 1 * i.val = i.val
  simp [hj]

private theorem entry_one (d : SL₂) (l k : Fin (1 : ℕ+)) : arthurEntry 1 d l k = 1 := by
  have h (j : Fin (1 : ℕ+)) : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
  simp [arthurEntry, h]

private theorem eval_weil (x : Key K) (hx : B.Presents x) (hc : x.G.CoTempered x.ψ)
    (b : B.C.Block) (hb : b ∈ (B.P x).blocks) (w : weilSubgroup P.F P.E) (d : SL₂) :
    (M.first b).val (w,d) = wdWeil (artinNorm P.F P.E) (M.first b) w := by
  have h (z : SL₂) : (M.first b).val (w,z) = (M.first b).val (w,1) := by
    calc
      _ = (M.first b).val ((w,1) * (1,z)) := by simp
      _ = _ := by rw [map_mul, M.first_trivial x hx hc b hb, mul_one]
  exact (h d).trans (h _).symm

end StarFieldModels

open StarFieldModels in
theorem starInducingField : StarInducingFieldStatement.{u,g,r,i,o,t,v,k} := by
  intro V _ _ K B P M A C he ext base ψF μ hμ x p hx hc hone j φ
  let b := p.gl j
  have hb : b ∈ (B.P x).blocks := by
    rw [p.blocks]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
      (.inr (Multiset.mem_map.mpr ⟨j, by simp, rfl⟩))))
  let m : ℕ+ := ⟨_,B.C.lPos b⟩
  let n : ℕ+ := ⟨_,B.C.arthurPos b⟩
  obtain ⟨δ,G,hδ,hG,ht,hs,hd,htr,hval⟩ := reindex (m := m) (n := n) (M.first b) (M.rep b)
    _ (M.tensor b) (M.simple_rep A b) (M.dual_rep C he b (p.selfDual j)) (m * 1) (mul_one m)
  let r := p.residual
  let ψ := r.ψ.val.out
  let ψ₀ := transportARep (M.move r).toMulEquiv (M.move r).symm.continuous ψ
  let F : StarFactors.{u} := {
    p := P.p
    F := P.F
    E := P.E
    lift := P.lift
    base := base
    ψF := ψF
    μ := μ
    selfDual := hμ
    h := m
    a := 1
    b := n
    ρ := wdWeil (artinNorm P.F P.E) (M.first b)
    simpleρ := M.simple_weil x hx hc b hb
    δ := δ
    deligne := by
      intro w d i j l k
      refine (hval (w,d) (finProdFinEquiv (i,l)) (finProdFinEquiv (j,k))).trans ?_
      rw [index_one m (mul_one m), index_one m (mul_one m), entry_one, mul_one]
      exact congrArg (fun z : ComplexGL m => z.val i j) (M.eval_weil x hx hc b hb w d)
    gl := G
    arthur := ht
    simple := hs
    dual := by cases hl : P.lift <;> rw [hl] at hd <;> exact hd
    n := r.G.degree
    ψ₀ := ψ₀
    φπ₀ := φ }
  let I : StarInducing.{u,g,r,i,o,t,v,k} p := {
    F := F
    one := hone
    j := j
    base := P.base
    extension := ext
    field := ⟨M.move x, M.agrees x⟩
    field₀ := ⟨M.move r, M.agrees r⟩
    degree₀ := rfl
    ldim := (congrArg PNat.val (mul_one m)).symm
    adim := rfl
    gl := fun w d a => (M.at_key x b w d a).trans (htr _)
    inducingParam := by
      refine ⟨ψ,Quotient.out_eq _,?_⟩
      intro w d a
      change trace (ψ.val ((w,d),a)).val = trace (ψ.val (((M.move r).symm (M.move r w),d),a)).val
      rw [ContinuousMulEquiv.symm_apply_apply] }
  exact ⟨I,rfl,rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl,hδ,hG,HEq.rfl⟩

end Langlands.Endoscopy.CoTempered
