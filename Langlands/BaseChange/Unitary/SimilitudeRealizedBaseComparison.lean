import Langlands.BaseChange.Unitary.SimilitudeMaxWittComparison
import Langlands.BaseChange.Unitary.SimilitudeEtaleTopology
import Langlands.BaseChange.Unitary.SimilitudeGlobalDatum
import Langlands.Shimura.Unitary.SimilitudePointTopology

/-! # Base-place comparison for realized similitude data -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura Langlands.Shimura.FiniteUnitary Langlands.Global NumberField
open _root_.Algebra _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

/-- A scalar-compatible ring equivalence is continuous for the two module topologies
when its scalar equivalence is continuous. -/
theorem continuous_ringEquiv_of_moduleTopology
    {R S A B : Type*} [CommRing R] [CommRing S] [Ring A] [Ring B]
    [Algebra R A] [Algebra S B] [TopologicalSpace R] [TopologicalSpace S]
    [IsTopologicalRing R] [IsTopologicalRing S] [TopologicalSpace A] [TopologicalSpace B]
    [IsModuleTopology R A] [IsModuleTopology S B]
    (s : R ≃+* S) (e : A ≃+* B) (hs : Continuous s)
    (he : ∀ r, e (algebraMap R A r) = algebraMap S B (s r)) : Continuous e := by
  let : ContinuousAdd B := IsModuleTopology.toContinuousAdd S B
  let : ContinuousSMul S B := IsModuleTopology.toContinuousSMul S B
  let f : A →ₛₗ[s.toRingHom] B :=
    { e.toRingHom.toAddMonoidHom with
      map_smul' := fun r a => by
        change e (r • a) = s r • e a
        rw [Algebra.smul_def, map_mul, he, Algebra.smul_def] }
  exact IsModuleTopology.continuous_of_linearMapₛₗ hs f

namespace SimilitudeModel

variable {F S : Type*} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel S n)

/-- The coefficient product carries the finite-dimensional module topology for
any continuous scalar map that makes it finite over the local field. -/
theorem coefficient_isModuleTopology (f : F →+* C.M) (hf : Continuous f)
    (hfin : letI := f.toAlgebra; Module.Finite F C.M) :
    letI := f.toAlgebra; IsModuleTopology F C.M := by
  let : Algebra F C.M := f.toAlgebra
  let : FiniteDimensional F C.M := hfin
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : ContinuousSMul F C.M := by
    constructor
    change Continuous (fun p : F × C.M => f p.1 * p.2)
    exact (hf.comp continuous_fst).mul continuous_snd
  exact isModuleTopologyOfFiniteDimensional

end SimilitudeModel

section BaseComparison

variable {F k M L B : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)
  (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

local notation "K₀" => FiniteCompletion k D.v₀
local notation "Z₀" => LocalCenter k M D.v₀
local notation "B₀" => LocalAlgebra k B D.v₀
local notation "σ₀" => localInvolution D.involution D.v₀
local notation "c₀" => localConjugation k M D.v₀

local instance centerTopology : TopologicalSpace Z₀ := moduleTopology K₀ Z₀
local instance algebraTopology : TopologicalSpace B₀ := moduleTopology K₀ B₀
local instance : Algebra F E.base.M := E.base.scalar.toAlgebra

variable (α : F ≃+* FiniteCompletion k D.v₀) (β : E.base.M ≃+* LocalCenter k M D.v₀)
  (hα : Continuous α) (hα' : Continuous α.symm)
  (hβ : ∀ x : F, β (E.base.scalar x) =
    algebraMap (FiniteCompletion k D.v₀) (LocalCenter k M D.v₀) (α x))
  (hconj : ∀ z, β (E.base.unitary.coefficientConjugation z) =
    localConjugation k M D.v₀ (β z))

private theorem baseCoefficientModuleTopology : IsModuleTopology F E.base.M :=
  E.base.coefficient_isModuleTopology E.base.scalar E.base.scalar_closedEmbedding.continuous
    (Module.finite_of_finrank_eq_succ E.quadratic)

include hα hα' hβ in
/-- The realized quadratic coefficient isomorphism and its inverse are continuous. -/
theorem realizedBaseCoefficient_continuous : Continuous β ∧ Continuous β.symm := by
  let : IsModuleTopology F E.base.M := baseCoefficientModuleTopology E
  refine ⟨continuous_ringEquiv_of_moduleTopology α β hα hβ,
    continuous_ringEquiv_of_moduleTopology α.symm β.symm hα' ?_⟩
  intro x
  apply β.injective
  change β (β.symm (algebraMap K₀ Z₀ x)) = β (E.base.scalar (α.symm x))
  rw [hβ, β.apply_symm_apply, α.apply_symm_apply]

/-- A chosen maximal-Witt chart at the realized place identifies its actual group
of points with the base local similitude model. -/
def realizedBaseGroupComparison (q : B₀ ≃ₐ[K₀] Matrix (Fin n) (Fin n) Z₀)
    (hq : ∀ x, q (σ₀ x) = maxWittAdjoint c₀ n (q x)) :
    E.base.G ≃ₜ* PlaceGroupPoints k (globalSimilitudeGroup D.basis D.involution.involution)
      (.inr D.v₀) := by
  letI : IsModuleTopology K₀ (Matrix (Fin n) (Fin n) Z₀) :=
    inferInstanceAs (IsModuleTopology K₀ (Fin n → Fin n → Z₀))
  letI : ContinuousAdd (Matrix (Fin n) (Fin n) Z₀) := IsModuleTopology.toContinuousAdd K₀ _
  letI : ContinuousAdd B₀ := IsModuleTopology.toContinuousAdd K₀ _
  obtain ⟨hβF, hβB⟩ := realizedBaseCoefficient_continuous D E α β hα hα' hβ
  let e := E.base.maxWittSimilitudesHomeomorph c₀ α β hconj hβ hβF hβB hα hα'
  let eq := (σ₀).similitudesHomeomorphOfRingEquivs (maxWittAdjoint c₀ n) q.toRingEquiv
    (RingEquiv.refl K₀) hq q.commutes
    (IsModuleTopology.continuous_of_linearMap q.toLinearMap)
    (IsModuleTopology.continuous_of_linearMap q.symm.toLinearMap) continuous_id continuous_id
  exact (e.trans eq.symm).trans
    (AlgebraInvolution.SchemeModel.affinePointsHomeomorph D.basis D.involution.involution
      (S := K₀)).symm

end BaseComparison

end Langlands.BaseChange.Unitary
