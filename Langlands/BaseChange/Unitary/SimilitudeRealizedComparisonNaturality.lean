import Langlands.BaseChange.Unitary.SimilitudeRealizedUpperComparison
import Langlands.BaseChange.Unitary.SimilitudeCyclicBorelAction
import Langlands.TraceFormula.AdelicGroupAutomorphism

/-! # Naturality of the realized similitude comparisons -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory Langlands.GroupScheme Langlands.Shimura Langlands.Shimura.FiniteUnitary
open Langlands.Global NumberField _root_.Algebra
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "K₀" => FiniteCompletion k D.v₀
local notation "Z₀" => LocalCenter k M D.v₀
local notation "B₀" => LocalAlgebra k B D.v₀
local notation "T₀" => (K₀ ⊗[k] L)
local notation "Z₁" => (T₀ ⊗[K₀] Z₀)
local notation "B₁" => (T₀ ⊗[k] B)
local notation "σ" => D.involution.involution
local notation "σ₀" => localInvolution D.involution D.v₀
local notation "σ₁" => D.involution.involution.baseChange T₀
local notation "c₀" => localConjugation k M D.v₀
local notation "G₀" => globalSimilitudeGroup D.basis D.involution.involution
local notation "G₁" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "A₀" => CommAlgCat.of k K₀
local notation "incl" => IsScalarTower.toAlgHom k K₀ T₀
local notation "gen" => AlgHom.restrictScalars k (AlgEquiv.toAlgHom (realizedUpperScalarAction D))
local notation "swap" => AlgEquiv.toAlgHom (Algebra.TensorProduct.comm k L K₀)

attribute [local instance] upperScalarTopology upperCoefficientTopology upperPointTopology

local instance basePointTopology :
    TopologicalSpace ((G₀).affinePoints A₀) :=
  (G₀).affinePointsTopologicalSpace A₀

/-- In the order of factors used for the completed scalar algebra, the Weil unit is the
scalar inclusion. -/
theorem realizedRestrictedPointsHomeomorph_unit (p : PlaceGroupPoints k G₀ (.inr D.v₀)) :
    realizedRestrictedPointsHomeomorph D ((G₀).affinePointsTarget (AffineWeil.unit k L G₀) A₀ p) =
      (G₀).affinePointMap (CommAlgCat.ofHom incl) p := by
  rw [realizedRestrictedPointsHomeomorph_apply, AffineWeil.unitGroundPointsEquiv_unit]
  change Lie.affineMap G₀ swap
    (Lie.affineMap G₀ Algebra.TensorProduct.includeRight p) = Lie.affineMap G₀ incl p
  rw [← Lie.affineMap_comp]
  have h : (swap).comp Algebra.TensorProduct.includeRight = incl := by
    ext t
    rfl
  rw [h]

/-- The generator on the Weil-restricted scheme acts on the cyclic-field factor of the
completed scalar algebra. -/
theorem realizedRestrictedPointsHomeomorph_action (p : PlaceGroupPoints k G₁ (.inr D.v₀)) :
    realizedRestrictedPointsHomeomorph D
        ((G₁).affinePointsTarget (AffineWeil.unitGaloisAction k L G₀ D.generator) A₀ p) =
      (G₀).affinePointMap (CommAlgCat.ofHom gen) (realizedRestrictedPointsHomeomorph D p) := by
  rw [realizedRestrictedPointsHomeomorph_apply, AffineWeil.unitGaloisAction_groundPoints,
    realizedRestrictedPointsHomeomorph_apply]
  let g := TensorGaloisPoint.coefficientConjugate k L K₀ D.generator
  let x := AffineWeil.unitGroundPointsEquiv k L G₀ A₀ p
  change Lie.affineMap G₀ swap (Lie.affineMap G₀ g x) = Lie.affineMap G₀ gen (Lie.affineMap G₀ swap x)
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  have h : (swap).comp g = (gen).comp swap := Algebra.TensorProduct.ext' fun _ _ => rfl
  rw [h]

set_option maxRecDepth 4000 in
/-- The prescribed Weil restriction automorphism on points at the distinguished place. -/
def realizedWeilGenerator : MulAut (PlaceGroupPoints k G₁ (.inr D.v₀)) :=
  let τ := (Langlands.TraceFormula.AdelicGroupAutomorphism.unitGaloisAut
    k L G₀ D.generator).asIso
  let f := (G₁).affinePointsTarget τ.hom A₀
  { toFun := f
    invFun := (G₁).affinePointsTarget τ.inv A₀
    left_inv := fun p => by
      change (p ≫ τ.hom.hom.hom) ≫ τ.inv.hom.hom = p
      rw [Category.assoc, ← Grp.comp_hom_hom, τ.hom_inv_id]
      rfl
    right_inv := fun p => by
      change (p ≫ τ.inv.hom.hom) ≫ τ.hom.hom.hom = p
      rw [Category.assoc, ← Grp.comp_hom_hom, τ.inv_hom_id]
      rfl
    map_mul' := f.map_mul }

variable (q : LocalAlgebra k B D.v₀ ≃ₐ[FiniteCompletion k D.v₀]
  Matrix (Fin n) (Fin n) (LocalCenter k M D.v₀))

private theorem realizedUpperAdjointChart_action (x : B₁) (i j : Fin n) :
    realizedUpperAdjointChart D q (AlgebraInvolution.changeCoefficients gen x) i j =
      realizedUpperCoefficientAction D (realizedUpperAdjointChart D q x i j) := by
  induction x using TensorProduct.inductionOn with
  | tmul t b =>
    rw [AlgebraInvolution.changeCoefficients_tmul, realizedUpperAdjointChart_tmul,
      realizedUpperAdjointChart_tmul]
    rfl
  | add x y hx hy =>
    simp only [map_add, Matrix.add_apply, hx, hy]

private theorem realizedUpperAdjointChart_inclusion (x : B₀) (i j : Fin n) :
    realizedUpperAdjointChart D q (AlgebraInvolution.changeCoefficients incl x) i j =
      (1 : T₀) ⊗ₜ[K₀] q x i j := by
  induction x using TensorProduct.inductionOn with
  | tmul t b =>
    rw [AlgebraInvolution.changeCoefficients_tmul, realizedUpperAdjointChart_tmul]
    change (algebraMap K₀ T₀ t) ⊗ₜ[K₀] q ((1 : K₀) ⊗ₜ[k] b) i j =
      (1 : T₀) ⊗ₜ[K₀] q (t ⊗ₜ[k] b) i j
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    congr 1
    have ht : t ⊗ₜ[k] b = t • ((1 : K₀) ⊗ₜ[k] b : B₀) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ht, map_smul, Matrix.smul_apply]
  | add x y hx hy =>
    simp only [map_add, Matrix.add_apply, hx, hy, TensorProduct.tmul_add]

section Models

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)
  (α : F ≃+* FiniteCompletion k D.v₀) (β : E.base.M ≃+* LocalCenter k M D.v₀)
  (e : E.extension.L ≃+* (FiniteCompletion k D.v₀ ⊗[k] L))
  (hα : Continuous α) (hα' : Continuous α.symm)
  (hβ : ∀ x : F, β (E.base.scalar x) =
    algebraMap (FiniteCompletion k D.v₀) (LocalCenter k M D.v₀) (α x))
  (hconj : ∀ z, β (E.base.unitary.coefficientConjugation z) =
    localConjugation k M D.v₀ (β z))
  (he : ∀ x : F, e (algebraMap F E.extension.L x) =
    algebraMap (FiniteCompletion k D.v₀) (FiniteCompletion k D.v₀ ⊗[k] L) (α x))

variable (hq : ∀ x, q (localInvolution D.involution D.v₀ x) =
  maxWittAdjoint (localConjugation k M D.v₀) n (q x))

local notation "toBase" => realizedBaseGroupComparison D E α β hα hα' hβ hconj q hq
local notation "toUpper" => realizedUpperGroupComparison D E α β e hα hα' hβ hconj he q hq
local notation "toAlgebra" => realizedUpperMatrixComparison D E α β e hα hα' hβ hconj he q hq
local notation "z" => realizedUpperCoefficient D E α β e hβ he
local notation "χ₀" => AlgebraInvolution.SchemeModel.affinePointsEquiv D.basis σ A₀
local notation "χ₁" => AlgebraInvolution.SchemeModel.affinePointsEquiv D.basis σ (CommAlgCat.of k T₀)
local notation "Q" => realizedUpperAdjointChart D q

private theorem upper_algebra_entry (x : E.upper.G) (i j : Fin n) :
    (Q) ((σ₁).underlyingUnit (toAlgebra x)).val i j = z (E.upper.linearMatrix x i j) := by
  change (Q) ((Q).symm ((z).mapMatrix (E.upper.linearMatrix x).val)) i j = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

private theorem upper_algebra_multiplier (x : E.upper.G) :
    (σ₁).multiplier (toAlgebra x) = Units.map e.toMonoidHom (E.upper.multiplier x) := rfl

private theorem base_algebra_entry (x : E.base.G) (i j : Fin n) :
    q ((σ₀).underlyingUnit (χ₀ (toBase x))).val i j = β (E.base.linearMatrix x i j) := by
  rw [← AlgebraInvolution.SchemeModel.affinePointsHomeomorph_apply]
  simp only [realizedBaseGroupComparison, ContinuousMulEquiv.trans_apply]
  let C := AlgebraInvolution.SchemeModel.affinePointsHomeomorph D.basis σ (S := K₀)
  change q ((σ₀).underlyingUnit (C (C.symm _))).val i j = _
  rw [ContinuousMulEquiv.apply_symm_apply]
  change q (q.symm (β.mapMatrix (E.base.linearMatrix x).val)) i j = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

private theorem base_algebra_multiplier (x : E.base.G) :
    (σ₀).multiplier (χ₀ (toBase x)) = Units.map α.toMonoidHom (E.base.multiplier x) := by
  rw [← AlgebraInvolution.SchemeModel.affinePointsHomeomorph_apply]
  simp only [realizedBaseGroupComparison, ContinuousMulEquiv.trans_apply]
  let C := AlgebraInvolution.SchemeModel.affinePointsHomeomorph D.basis σ (S := K₀)
  change (σ₀).multiplier (C (C.symm _)) = _
  rw [ContinuousMulEquiv.apply_symm_apply]
  rfl

set_option maxRecDepth 4000 in
private theorem upper_algebra_apply (x : E.upper.G) :
    χ₁ (realizedRestrictedPointsHomeomorph D (toUpper x)) = toAlgebra x := by
  let : IsTopologicalRing T₀ := IsModuleTopology.isTopologicalRing K₀ T₀
  rw [← AlgebraInvolution.SchemeModel.affinePointsHomeomorph_apply]
  simp only [realizedUpperGroupComparison, ContinuousMulEquiv.trans_apply]
  let C := AlgebraInvolution.SchemeModel.affinePointsHomeomorph D.basis σ (S := T₀)
  let W := realizedRestrictedPointsHomeomorph D
  change C (W (W.symm (C.symm (toAlgebra x)))) = toAlgebra x
  rw [ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]

local notation "act" => affinePointsTarget G₁ (AffineWeil.unitGaloisAction k L G₀ D.generator) A₀
local notation "unit" => affinePointsTarget G₀ (AffineWeil.unit k L G₀) A₀

/-- A realization compatible with the prescribed generator gives an equivariant
identification of the upper similitude group with actual points. -/
theorem realizedUpperGroupComparison_action [NeZero n]
    (hact : ∀ s : E.extension.L, e (E.generator s) = gen (e s)) (x : E.upper.G) :
    toUpper (E.action x) = act (toUpper x) := by
  apply (realizedRestrictedPointsHomeomorph D).injective
  apply (χ₁).injective
  rw [realizedRestrictedPointsHomeomorph_action, affinePointMap_apply,
    AlgebraInvolution.SchemeModel.affinePointsEquiv_naturality, upper_algebra_apply,
    upper_algebra_apply]
  change (toAlgebra (E.action x) : (σ₁).similitudes) =
    (σ).pointsMap gen (toAlgebra x)
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    apply (Q).injective
    ext i j
    change (Q) ((σ₁).underlyingUnit (toAlgebra (E.action x))).val i j =
      (Q) (AlgebraInvolution.changeCoefficients gen ((σ₁).underlyingUnit (toAlgebra x)).val) i j
    rw [upper_algebra_entry, realizedUpperAdjointChart_action, upper_algebra_entry,
      E.linearMatrix_action]
    exact realizedUpperCoefficient_action D E α β e hβ he hact _
  · apply Units.ext
    change ((σ₁).multiplier (toAlgebra (E.action x))).val =
      gen (((σ₁).multiplier (toAlgebra x)).val)
    rw [upper_algebra_multiplier, upper_algebra_multiplier, E.action_multiplier]
    exact hact _

/-- Scalar extension in the matrix groups realizes the Weil restriction unit on actual
local points. Both group identifications use the same chart over the base completion. -/
theorem realizedUpperGroupComparison_baseChange (x : E.base.G) :
    toUpper (E.baseChange x) = unit (toBase x) := by
  apply (realizedRestrictedPointsHomeomorph D).injective
  apply (χ₁).injective
  rw [realizedRestrictedPointsHomeomorph_unit, affinePointMap_apply,
    AlgebraInvolution.SchemeModel.affinePointsEquiv_naturality, upper_algebra_apply]
  change (toAlgebra (E.baseChange x) : (σ₁).similitudes) = (σ).pointsMap incl (χ₀ (toBase x))
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    apply (Q).injective
    ext i j
    change (Q) ((σ₁).underlyingUnit (toAlgebra (E.baseChange x))).val i j =
      (Q) (AlgebraInvolution.changeCoefficients incl ((σ₀).underlyingUnit (χ₀ (toBase x))).val) i j
    rw [upper_algebra_entry, realizedUpperAdjointChart_inclusion, base_algebra_entry]
    change z (E.coefficientExtend (E.base.linearMatrix x i j)) = _
    exact realizedUpperCoefficient_extend D E α β e hβ he _
  · apply Units.ext
    change ((σ₁).multiplier (toAlgebra (E.baseChange x))).val =
      incl (((σ₀).multiplier (χ₀ (toBase x))).val)
    rw [upper_algebra_multiplier, base_algebra_multiplier]
    exact he _

set_option maxRecDepth 4000 in
/-- The upper comparison preserves the ordered cyclic norm. -/
theorem realizedUpperGroupComparison_norm [NeZero n]
    (hact : ∀ s : E.extension.L, e (E.generator s) = gen (e s)) (x : E.upper.G) :
    toUpper (E.norm x) = orderedNorm (realizedWeilGenerator D) E.degree (toUpper x) :=
  orderedNorm_hom (toUpper).toMulEquiv.toMonoidHom E.action (realizedWeilGenerator D)
    (realizedUpperGroupComparison_action D q E α β e hα hα' hβ hconj he hq hact) E.degree x

end Models

end Langlands.BaseChange.Unitary
