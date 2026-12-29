import Langlands.Endoscopy.Weighted.OriginIwasawa
import Langlands.Endoscopy.Weighted.FacetOriginPinning
import Langlands.Endoscopy.Weighted.PinnedWordSignGroup
import Langlands.Endoscopy.Weighted.FacetSplitRootMaps
import Langlands.Endoscopy.Weighted.PinnedNormalizerWord
import Langlands.GroupScheme.ChevalleyIntegral.IntegralRetraction
import Langlands.GroupScheme.Lie.BracketBaseChange

/-! # Signed Chevalley matrices and detection of chart coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open SplitExistence PinnedWordSign
open scoped CategoryTheory.MonObj GeometricLie Classical Langlands.GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F K
attribute [local instance] affineBaseChange rootsFinite

local instance finiteChange {G : GroupScheme (Spec (CommRingCat.of F))}
    [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- A matrix model in which the chart root vectors are the signed first divided powers. -/
structure SignedModel (C : Chart R P) where
  E : ChevalleyData C.p.toSplitPinning.rootDatum C.p.toSplitPinning.base
  H : E.ChevGroup K
  sign : R → K
  unit (a : R) : sign a = 1 ∨ sign a = -1
  rootMatrix (a : R) : pinnedLieMatrix (p := C.p.toSplitPinning) H (C.raw a) =
    sign a • E.eF (C.L.index.symm a)

namespace SignedModel

private theorem word_eq {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    {Q : RootDatum J X Y} {b : Q.Base} {β : Type*} (f : β → b.support) (l : List β) (χ : X) :
    weylWord Q b (l.map f) χ = (l.map fun j => Q.reflection (f j).val).prod χ := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.map_cons, weylWord_cons, ih, List.prod_cons, LinearEquiv.mul_apply]

theorem nonempty {w : Words R} (hw : C.FromWords w) : Nonempty C.SignedModel := by
  have := infinite_of_isSepClosed K
  have : Module.Finite ℤ (characterLattice C.p.toSplitPinning.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite C.p.toSplitPinning.isSplitTorus).2
  have : C.p.toSplitPinning.rootDatum.IsReduced := C.p.toSplitPinning.isReduced
  obtain ⟨S⟩ := nonempty_simpleRootData C.p.toSplitPinning.rootDatum C.p.toSplitPinning.base
  let E := S.toChevalleyLieData.toChevalleyData
  obtain ⟨M⟩ := E.nonempty_chevGroup K
  obtain ⟨b, m, -, hraw⟩ := hw
  have hs (a : R) : ∃ z : K, (z = 1 ∨ z = -1) ∧
      pinnedLieMatrix (p := C.p.toSplitPinning) M (C.raw a) = z • E.eF (C.L.index.symm a) := by
    let j := C.L.index.symm a
    let l := (w.word a).map b
    let d := b (w.start a)
    have hj : C.p.toSplitPinning.rootDatum.root j = weylWord C.p.toSplitPinning.rootDatum
        C.p.toSplitPinning.base l (C.p.toSplitPinning.rootDatum.root d.val) := by
      rw [← C.L.root, show C.L.index j = a from C.L.index.apply_symm_apply a]
      refine Eq.trans ?_ (word_eq b (w.word a) (C.p.rootDatum.root d.val)).symm
      apply PinnedWord.eq_of_mem_weightSpace (C.nonzero a) (C.mem a)
      rw [hraw a]
      exact m.simpleWord_mem_weightSpace b (w.word a) (C.p.pinning.rootVector_mem d)
    obtain ⟨ε, hε, he⟩ := (SimpleRootData.isRootOp_rootOp (S := S) j).exists_eq_pow_smul
      (SimpleRootData.isRootOp_wordOp l d hj)
    refine ⟨ε, by rcases hε with rfl | rfl <;> simp, ?_⟩
    have h := lieMat_word_rootVector S M m (exists_ne_zero_one_add_ne_zero K) l d
    change pinnedLieMatrix (p := C.p.toSplitPinning) M
      (adjoint _ K (l.map m.simpleLift).prod (C.p.pinning.rootVector d)) =
      (S.wordOp l d 1).map (Int.castRingHom K) at h
    rw [he 1, pow_one, map_int_zsmul, ← Int.cast_smul_eq_zsmul K] at h
    rw [hraw a]
    unfold l at h
    rw [List.map_map] at h
    exact h
  choose z hz hmat using hs
  exact ⟨⟨E, M, z, hz, hmat⟩⟩

variable (T : C.SignedModel)

abbrev wt := C.modelWeight T.E

def mat := C.modelMap T.H (C.p.toSplitPinning.chevalleyIso T.H).groupIso

theorem mat_apply (v : Additive (lieKernel C.G K)) :
    T.mat v = pinnedLieMatrix (p := C.p.toSplitPinning) T.H
      ((Lie.kernelBaseChangeLinearEquiv F K C.G K).symm (adjoint C.G K C.g⁻¹ v)) := rfl

theorem injective : Function.Injective T.mat := by
  intro v w h
  rw [mat_apply, mat_apply] at h
  have e := (Lie.kernelBaseChangeLinearEquiv F K C.G K).symm.injective
    (pinnedLieMatrix_injective (p := C.p.toSplitPinning) T.H h)
  have h' := congrArg (adjoint C.G K C.g) e
  rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h'

theorem mat_lie (v w : Additive (lieKernel C.G K)) :
    T.mat ⁅v, w⁆ = T.mat v * T.mat w - T.mat w * T.mat v := by
  let L := Lie.kernelBaseChangeLinearEquiv F K C.G K
  have aux (x y : Additive (lieKernel C.G K)) : L.symm ⁅x, y⁆ = ⁅L.symm x, L.symm y⁆ := by
    apply L.injective
    unfold L
    rw [Lie.kernelBaseChangeLinearEquiv_lie, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [mat_apply, Lie.adjoint_lie, aux, pinnedLieMatrix_lie, mat_apply, mat_apply]

theorem mat_root (a : R) : T.mat (C.root a) = T.sign a • T.E.eF (C.L.index.symm a) := by
  rw [mat_apply, Chart.root, Chart.adjoint_inv_adjoint, LinearEquiv.symm_apply_apply, T.rootMatrix]

theorem mat_expand (v : Additive (lieKernel C.G K)) : T.mat v =
    Matrix.diagonal (fun c => (C.expand.symm v).1 (T.wt c)) +
      ∑ a : R, (C.expand.symm v).2 a • T.mat (C.root a) := by
  have h := C.modelMap_expand (C.p.toSplitPinning.chevalleyIso T.H).square
    (chevalleyIso_charOf C.p.toSplitPinning T.H) (C.expand.symm v).1 (C.expand.symm v).2
  rw [Prod.mk.eta, LinearEquiv.apply_symm_apply] at h
  simp only [mat, Chart.root, modelMap_root]
  exact h

theorem power_weight (a : R) (n : ℕ) : IsWtHom T.wt (n • D.datum.root a)
    (T.E.e (C.L.index.symm a) n) := by
  intro c d h
  apply C.L.weight.injective
  simp only [wt, modelWeight, map_add, map_nsmul, LinearEquiv.apply_symm_apply]
  rw [T.E.e_weight _ _ _ _ h, ← C.L.root, Equiv.apply_symm_apply]

theorem root_weight (a : R) : IsWtHom T.wt (D.datum.root a) (T.mat (C.root a)) := by
  rw [mat_root]
  have h := T.power_weight a 1
  rw [one_smul] at h
  exact (h.map (Int.castRingHom K)).smul _

theorem diag (v : Additive (lieKernel C.G K)) (c : Fin T.E.n) :
    T.mat v c c = (C.expand.symm v).1 (T.wt c) := by
  rw [T.mat_expand v, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.sum_apply,
    Finset.sum_eq_zero, add_zero]
  intro a _
  have h : T.mat (C.root a) c c = 0 := by
    by_contra hn
    exact D.datum.ne_zero a (add_left_cancel ((T.root_weight a c c hn).symm.trans
      (add_zero _).symm))
  rw [Matrix.smul_apply, h, smul_zero]

/-- The integral linear form dual to the first root operator extracts the signed
root coordinate, even when the residue characteristic divides some of its entries. -/
theorem extract (a : R) (v : Additive (lieKernel C.G K)) :
    T.E.integralRootCoord (C.L.index.symm a) (T.mat v) = (C.expand.symm v).2 a * T.sign a := by
  apply T.E.integralRootCoord_eq
  intro c d hcd
  have h := T.power_weight a 1 c d hcd
  rw [one_smul] at h
  have hne : c ≠ d := by
    rintro rfl
    exact D.datum.ne_zero a (add_left_cancel (h.symm.trans (add_zero _).symm))
  rw [T.mat_expand v, Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, zero_add,
    Matrix.sum_apply, Finset.sum_eq_single a]
  · simp only [mat_root, Matrix.smul_apply, smul_eq_mul, mul_assoc, ChevalleyData.eF,
      Matrix.map_apply, eq_intCast]
  · intro b _ hba
    have hb : T.mat (C.root b) c d = 0 := by
      by_contra hn
      exact hba (Subtype.ext (D.datum.root.injective
        (add_left_cancel ((T.root_weight b c d hn).symm.trans h))))
    rw [Matrix.smul_apply, hb, smul_zero]
  · simp

theorem sign_ne (a : R) : T.sign a ≠ 0 := by rcases T.unit a with h | h <;> simp [h]

theorem sign_ord (a : R) : ord (T.sign a) = 0 := by rcases T.unit a with h | h <;> simp [h]

theorem weight_iff (χ : D.X) (v : Additive (lieKernel C.G K)) :
    C.HasWeight χ v ↔ IsWtHom T.wt χ (T.mat v) := by
  constructor
  · intro hv
    rw [T.mat_expand v]
    apply IsWtHom.add
    · intro c d h
      by_cases hcd : c = d
      · subst d
        by_cases hχ : χ = 0
        · rw [hχ, add_zero]
        · exact (h (by rw [Matrix.diagonal_apply_eq, hv.1 hχ, LinearMap.zero_apply])).elim
      · exact (h (Matrix.diagonal_apply_ne _ hcd)).elim
    · apply IsWtHom.sum
      intro b _
      by_cases hb : D.datum.root b = χ
      · rw [← hb]; exact (T.root_weight b).smul _
      · rw [hv.2 b hb, zero_smul]; exact IsWtHom.zero _
  · intro h
    constructor
    · intro hχ
      refine LinearMap.ext_on_range (C.modelWeight_span T.E) fun c => ?_
      change (C.expand.symm v).1 (T.wt c) = 0
      rw [← T.diag]
      by_contra hn
      exact hχ (add_left_cancel ((h c c hn).symm.trans (add_zero _).symm))
    · intro a ha
      have he := T.extract a v
      have h0 : T.E.integralRootCoord (C.L.index.symm a) (T.mat v) = 0 := by
        apply T.E.integralRootCoord_eq
        intro c d hcd
        rw [zero_mul]
        by_contra hn
        have ht := T.power_weight a 1 c d hcd
        rw [one_smul] at ht
        exact ha (add_left_cancel (ht.symm.trans (h c d hn)))
      exact (mul_eq_zero.mp (he.symm.trans h0)).resolve_right (T.sign_ne a)

/-- At every depth the bound at the origin is exactly the entrywise matrix bound. -/
theorem bound_iff (d : ℚ) (v : Additive (lieKernel C.G K)) :
    C.splitBound 0 d v ↔ ∀ c c', ((d : ℝ) : WithTop ℝ) ≤ ord (T.mat v c c') := by
  constructor
  · intro hv c c'
    have hi (a : R) (p q : Fin T.E.n) :
        0 ≤ ord (C.modelRoot T.H (C.p.toSplitPinning.chevalleyIso T.H).groupIso a p q) := by
      change 0 ≤ ord (pinnedLieMatrix (p := C.p.toSplitPinning) T.H (C.raw a) p q)
      rw [T.rootMatrix, Matrix.smul_apply, smul_eq_mul, AddValuation.map_mul, T.sign_ord,
        zero_add]
      exact zero_le_addValuation_intCast _ _
    simpa only [LinearMap.zero_apply, Rat.cast_zero, add_zero, sub_zero] using!
      (C.matrixRealizationOfChevalley T.H hi).entry_bound hv c c'
  · intro h
    constructor
    · exact WeightedValuationEigenvalue.le_of_span ord (C.expand.symm v).1 T.wt
        (C.modelWeight_span T.E) (fun c => by rw [← T.diag]; exact h c c)
    · intro a
      have hd : rootDepth (0 : ToralPoint D ℚ) d a = d := by simp [rootDepth]
      rw [hd]
      have he := congrArg ord (T.extract a v)
      rw [AddValuation.map_mul, T.sign_ord, add_zero] at he
      rw [← he]
      unfold ChevalleyData.integralRootCoord
      apply AddValuation.map_le_sum
      intro p _
      rw [AddValuation.map_mul]
      exact le_trans (zero_add _).symm.le (add_le_add (zero_le_addValuation_intCast _ _) (h _ _))

end SignedModel
end Langlands.Endoscopy.Weighted.Facet.Chart
