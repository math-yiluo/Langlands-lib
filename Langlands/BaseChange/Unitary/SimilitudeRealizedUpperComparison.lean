import Langlands.BaseChange.Unitary.SimilitudeRealizedUpperAdjoint
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.AdelicSpaceLevelTopologyProof
import Langlands.GroupScheme.AffineWeilTensorPointTopology

/-! # Upper similitude points at the realized place -/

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
local notation "T₀'" => (L ⊗[k] K₀)
local notation "Z₁" => (T₀ ⊗[K₀] Z₀)
local notation "B₁" => (T₀ ⊗[k] B)
local notation "σ₀" => localInvolution D.involution D.v₀
local notation "σ₁" => D.involution.involution.baseChange T₀
local notation "c₀" => localConjugation k M D.v₀
local notation "c₁" => AlgebraInvolution.baseChange (localConjugation k M D.v₀) T₀
local notation "G₀" => globalSimilitudeGroup D.basis D.involution.involution
local notation "G₁" => restrictedSimilitudeGroup D.basis D.involution.involution L

attribute [local instance] upperScalarTopology upperCoefficientTopology

local instance swappedScalarTopology : TopologicalSpace T₀' :=
  .induced (Algebra.TensorProduct.comm k L K₀) inferInstance

local instance upperPointTopology :
    TopologicalSpace ((G₀).affinePoints (CommAlgCat.of k T₀)) :=
  (G₀).affinePointsTopologicalSpace (CommAlgCat.of k T₀)

local instance swappedGroundPointTopology :
    TopologicalSpace ((G₀).affinePoints (CommAlgCat.of k T₀')) :=
  (G₀).affinePointsTopologicalSpace (CommAlgCat.of k T₀')

local instance swappedExtendedPointTopology :
    TopologicalSpace ((AffineWeil.unitBaseChange k L G₀).affinePoints (CommAlgCat.of L T₀')) :=
  (AffineWeil.unitBaseChange k L G₀).affinePointsTopologicalSpace (CommAlgCat.of L T₀')

/-- In the order of factors used for the scalar module, restricted points identify with
points of the original group over the completed scalar algebra. -/
def realizedRestrictedPointsHomeomorph :
    PlaceGroupPoints k G₁ (.inr D.v₀) ≃ₜ* (G₀).affinePoints (CommAlgCat.of k T₀) := by
  let a := Algebra.TensorProduct.comm k L K₀
  let swap : T₀' ≃ₜ T₀ := a.toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩
  let : LocallyCompactSpace K₀ :=
    AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace k D.v₀
  let : SecondCountableTopology K₀ := finiteCompletion_secondCountableTopology k D.v₀
  let : IsTopologicalRing T₀ := IsModuleTopology.isTopologicalRing K₀ T₀
  let : IsTopologicalRing T₀' :=
    IsTopologicalSemiring.toIsTopologicalRing
      { toContinuousAdd := continuousAdd_induced a.toRingHom
        toContinuousMul := continuousMul_induced a.toRingHom }
  let b := (Module.finBasis k L).baseChange K₀
  let coord : T₀ ≃ₜ (Fin (Module.finrank k L) → K₀) :=
    { toEquiv := b.equivFun.toEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap }
  let : T2Space T₀ := coord.symm.t2Space
  let : LocallyCompactSpace T₀ := coord.locallyCompactSpace_iff.mpr inferInstance
  let : T2Space T₀' := swap.symm.t2Space
  let : LocallyCompactSpace T₀' := swap.locallyCompactSpace_iff.mpr inferInstance
  have htensor (b : L) : Continuous (fun t : K₀ => b ⊗ₜ[k] t) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun t : K₀ => a (b ⊗ₜ[k] t))
    have h (t : K₀) : a (b ⊗ₜ[k] t) = t • ((1 : K₀) ⊗ₜ[k] b : T₀) := by
      rw [Algebra.TensorProduct.comm_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp_rw [h]
    exact continuous_id.smul (continuous_const (y := ((1 : K₀) ⊗ₜ[k] b : T₀)))
  let f := CommAlgCat.ofHom a.toAlgHom
  let g := CommAlgCat.ofHom a.symm.toAlgHom
  let pointsSwap : (G₀).affinePoints (CommAlgCat.of k T₀') ≃ₜ*
      (G₀).affinePoints (CommAlgCat.of k T₀) :=
    { toFun := (G₀).affinePointMap f
      invFun := (G₀).affinePointMap g
      left_inv := fun p => by
        have h : f ≫ g = 𝟙 _ := CommAlgCat.hom_ext (AlgHom.ext a.symm_apply_apply)
        change (((G₀).affinePointMap g).comp ((G₀).affinePointMap f)) p = p
        rw [← affinePointMap_comp, h, affinePointMap_id]
        rfl
      right_inv := fun p => by
        have h : g ≫ f = 𝟙 _ := CommAlgCat.hom_ext (AlgHom.ext a.apply_symm_apply)
        change (((G₀).affinePointMap f).comp ((G₀).affinePointMap g)) p = p
        rw [← affinePointMap_comp, h, affinePointMap_id]
        rfl
      map_mul' := map_mul _
      continuous_toFun := (G₀).continuous_affinePointMap f swap.continuous
      continuous_invFun := (G₀).continuous_affinePointMap g swap.symm.continuous }
  exact (AffineWeil.tensorPointsHomeomorph k L K₀
      (AffineWeil.unitBaseChange k L G₀) htensor).trans
    ((affinePointsBaseChangeContinuousMulEquiv k L T₀' G₀).symm.trans pointsSwap)

@[simp] theorem realizedRestrictedPointsHomeomorph_apply
    (p : PlaceGroupPoints k G₁ (.inr D.v₀)) :
    realizedRestrictedPointsHomeomorph D p =
      (G₀).affinePointMap (CommAlgCat.ofHom (Algebra.TensorProduct.comm k L K₀).toAlgHom)
        (AffineWeil.unitGroundPointsEquiv k L G₀ (CommAlgCat.of k K₀) p) := rfl

section MatrixComparison

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

local instance upperAlgebraTopology : TopologicalSpace B₁ := moduleTopology T₀ B₁

/-- The upper matrix model and the scalar-extended algebra with adjoint have the same
group of similitudes, including the multiplier and the topology. -/
def realizedUpperMatrixComparison (α : F ≃+* K₀) (β : E.base.M ≃+* Z₀)
    (e : E.extension.L ≃+* T₀) (hα : Continuous α) (hα' : Continuous α.symm)
    (hβ : ∀ x : F, β (E.base.scalar x) = algebraMap K₀ Z₀ (α x))
    (hconj : ∀ z, β (E.base.unitary.coefficientConjugation z) = c₀ (β z))
    (he : ∀ x : F, e (algebraMap F E.extension.L x) = algebraMap K₀ T₀ (α x))
    (q : B₀ ≃ₐ[K₀] Matrix (Fin n) (Fin n) Z₀)
    (hq : ∀ x, q (σ₀ x) = maxWittAdjoint c₀ n (q x)) :
    E.upper.G ≃ₜ* D.involution.involution.Points T₀ := by
  let z := realizedUpperCoefficient D E α β e hβ he
  obtain ⟨heF, heB⟩ := realizedUpperScalar_continuous D E α e he hα hα'
  obtain ⟨hzF, hzB⟩ := realizedUpperCoefficient_continuous D E α β e hβ he hα hα'
  let m := E.upper.maxWittSimilitudesHomeomorph c₁ e z
    (realizedUpperCoefficient_conj D E α β e hβ he hconj)
    (realizedUpperCoefficient_scalar D E α β e hβ he) hzF hzB heF heB
  let q₁ := realizedUpperAdjointChart D q
  obtain ⟨hqF, hqB⟩ := realizedUpperAdjointChart_continuous D q
  let r := (σ₁).similitudesHomeomorphOfRingEquivs (maxWittAdjoint c₁ n)
    q₁.toRingEquiv (RingEquiv.refl T₀) (realizedUpperAdjointChart_involution D q hq)
    q₁.commutes hqF hqB continuous_id continuous_id
  exact m.trans r.symm

/-- The upper local model realizes the actual restricted group at the prescribed place,
using the scalar extension of the chosen base chart. -/
def realizedUpperGroupComparison (α : F ≃+* K₀) (β : E.base.M ≃+* Z₀)
    (e : E.extension.L ≃+* T₀) (hα : Continuous α) (hα' : Continuous α.symm)
    (hβ : ∀ x : F, β (E.base.scalar x) = algebraMap K₀ Z₀ (α x))
    (hconj : ∀ z, β (E.base.unitary.coefficientConjugation z) = c₀ (β z))
    (he : ∀ x : F, e (algebraMap F E.extension.L x) = algebraMap K₀ T₀ (α x))
    (q : B₀ ≃ₐ[K₀] Matrix (Fin n) (Fin n) Z₀)
    (hq : ∀ x, q (σ₀ x) = maxWittAdjoint c₀ n (q x)) :
    E.upper.G ≃ₜ* PlaceGroupPoints k G₁ (.inr D.v₀) :=
  let : IsTopologicalRing T₀ := IsModuleTopology.isTopologicalRing K₀ T₀
  (realizedUpperMatrixComparison D E α β e hα hα' hβ hconj he q hq).trans
    ((AlgebraInvolution.SchemeModel.affinePointsHomeomorph D.basis D.involution.involution
      (S := T₀)).symm.trans (realizedRestrictedPointsHomeomorph D).symm)

end MatrixComparison

end Langlands.BaseChange.Unitary
