import Langlands.BaseChange.TwistedCharacter.CyclicNormAdjointSemisimple
import Langlands.BaseChange.TwistedCharacter.MatrixSemisimplicity
import Langlands.Shimura.Unitary.KottwitzSplitChartNormCoordinates
import Langlands.Shimura.Unitary.KottwitzSplitChartSemisimpleCoordinates

/-! # Cyclic field factors at semisimple norms of split charts -/

noncomputable section

open NumberField IsDedekindDomain
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.Unramified Langlands.JacquetLanglands

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] padicFieldCharZero splitGeometricBaseAlgebra extensionAlgebraInst
  extensionScalarTowerInst factorAlgebra factorFieldAlgebra factorField_isScalarTower
  heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  factorTopology factor_isModuleTopology factor_isTopologicalRing

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (q : FinitePlacesAbove K (rationalPrimePlace p))
  (e : q.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p)

local notation "F" => PadicField.Carrier (splitPlaceField q)
local notation "L" => PadicField.Carrier (factorField D q e)
local notation "R" =>
  HeightOneSpectrum.adicCompletion K (Subtype.val q) ⊗[BaseField p] D.extension.field.Carrier

/-- Continuous coordinates of an extension chart factor in copies of the compositum field.
The twist shifts the coordinates. At the last coordinate it applies the automorphism of the
compositum field induced by a full cycle of the tensor Frobenius, which in general differs from
the relative Frobenius of the compositum over `F`. -/
structure SplitChartCyclicFactor where
  tailLength : ℕ
  degree : ℕ
  algebraEquiv : R ≃ₐ[F] (Fin (tailLength + 1) → L)
  frobenius : L ≃ₐ[F] L
  degree_eq : (tailLength + 1) * degree = localDegree p θ nfun * j
  isCyclicAlgebra : IsCyclicAlgebra frobenius degree
  apply_eq_projection : ∀ a i,
    algebraEquiv a i = factorProjection D q e ((factorFrobeniusOver D q ^ (i : ℕ)) a)
  shift : ∀ a (i : Fin tailLength),
    algebraEquiv (factorFrobeniusOver D q a) i.castSucc = algebraEquiv a i.succ
  wrap : ∀ a, algebraEquiv (factorFrobeniusOver D q a) (Fin.last tailLength) =
    frobenius (algebraEquiv a 0)
  continuous_toFun : Continuous algebraEquiv
  continuous_invFun : Continuous algebraEquiv.symm

omit [Module.Finite ℚ A] in
/-- The factor projection supplies cyclic coordinates that are continuous in both directions. -/
theorem nonempty_splitChartCyclicFactor : Nonempty (SplitChartCyclicFactor D q e) := by
  obtain ⟨m, d, cc, τ, hmd, hτ, hcoord, hshift, hwrap⟩ :=
    exists_cyclicCoordinates (isCyclicAlgebra_factorFrobeniusOver D q)
      (factorProjection_surjective D q e)
  let : IsModuleTopology F L := PadicField.padicTowerModuleTopology p _ _
  let : ContinuousAdd (Fin (m + 1) → L) := IsModuleTopology.toContinuousAdd F _
  let : ContinuousSMul F (Fin (m + 1) → L) := IsModuleTopology.toContinuousSMul F _
  let : ContinuousAdd R := IsModuleTopology.toContinuousAdd F _
  let : ContinuousSMul F R := IsModuleTopology.toContinuousSMul F _
  exact ⟨⟨m, d, cc, τ, hmd, hτ, hcoord, hshift, hwrap,
    IsModuleTopology.continuous_of_linearMap cc.toLinearMap,
    IsModuleTopology.continuous_of_linearMap cc.symm.toLinearMap⟩⟩

/-- A choice of the continuous cyclic coordinates at an extension chart factor. -/
def splitChartCyclicFactor : SplitChartCyclicFactor D q e :=
  Classical.choice (nonempty_splitChartCyclicFactor D q e)

namespace SplitChartCyclicFactor

variable {D q e} (C : SplitChartCyclicFactor D q e)

/-- On general linear groups the algebra coordinates give topological group coordinates. -/
def groupEquiv : GeneralLinear n R ≃ₜ* (Fin (C.tailLength + 1) → GeneralLinear n L) :=
  cyclicProductGLCoordinates C.algebraEquiv C.continuous_toFun C.continuous_invFun

/-- The ordered product of the matrix coordinates is the point on the field factor. -/
def orderedProduct (z : GeneralLinear n R) : GeneralLinear n L :=
  (List.ofFn (C.groupEquiv z)).prod

omit [Module.Finite ℚ A] in
/-- Norm association is carried to the ordered product on the field factor. -/
theorem isNormAssociated_orderedProduct_iff (z : GeneralLinear n R) (b : GeneralLinear n F) :
    IsNormAssociated C.frobenius C.degree (C.orderedProduct z) b ↔
      IsNormAssociated (factorFrobeniusOver D q) (localDegree p θ nfun * j) z b := by
  have hσ : factorFrobeniusOver D q ^ ((C.tailLength + 1) * C.degree) = 1 := by
    rw [C.degree_eq]
    exact factorFrobeniusOver_pow_eq_one D q
  have h := (cyclicProductGLCoordinates_normAssociated_iff C.algebraEquiv C.continuous_toFun
    C.continuous_invFun C.shift C.wrap C.degree hσ z b).symm
  exact h.trans (Iff.of_eq (congrArg
    (fun d => IsNormAssociated (factorFrobeniusOver D q) d z b) C.degree_eq))

/-- The cyclic norm of the ordered product is semisimple if the associated base matrix is
semisimple. -/
theorem hasSemisimpleCyclicNorm_of_isNormAssociated {z : GeneralLinear n R} {b : GeneralLinear n F}
    (h : IsNormAssociated (factorFrobeniusOver D q) (localDegree p θ nfun * j) z b)
    (hb : IsSemisimpleMatrix b.val) : HasSemisimpleCyclicNorm C.frobenius C.degree
      (C.orderedProduct z) := by
  obtain ⟨a, ha⟩ := (C.isNormAssociated_orderedProduct_iff z b).mpr h
  unfold HasSemisimpleCyclicNorm
  apply (isSemisimple_toLin'_conj_iff a _).mp
  change IsSemisimpleMatrix (a⁻¹ * cyclicNorm C.frobenius C.degree (C.orderedProduct z) * a).val
  rw [ha]
  exact (isSemisimple_toLin'_map_iff (algebraMap F L) b.val).mpr hb

end SplitChartCyclicFactor

/-- At each upper place, the ordered product on the field factor has semisimple cyclic norm
whenever the extension point is associated with a semisimple base point. -/
theorem hasSemisimpleCyclicNorm_upperFactor (hsplit : IsSplitAbovePrime E K p)
    (q : UpperPlace E K p) {e : q.1.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p}
    (C : SplitChartCyclicFactor D q.1 e)
    {gamma x : LocalPoints σ (rationalPrimePlace p)} {δ : D.ExtensionPoints}
    (hss : IsSemisimple D.geometric gamma) (hx : IsStablyConjugate gamma x)
    (hδ : D.IsNormOf gamma δ) :
    HasSemisimpleCyclicNorm C.frobenius C.degree (C.orderedProduct (upperFactor D hsplit q δ)) :=
  C.hasSemisimpleCyclicNorm_of_isNormAssociated
    (upperFactor_isNormAssociated_of_isNormOf D hsplit hx hδ q)
    (isSemisimple_baseCoordinates D hsplit hss hx q)

end Langlands.Shimura.KottwitzLocal
