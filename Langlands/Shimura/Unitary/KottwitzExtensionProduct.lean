import Langlands.Shimura.Unitary.KottwitzExtensionMatrices

/-! # The common multiplier group over the Frobenius extension -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.BaseChange Langlands.BaseChange.Unitary Langlands.Global
open Langlands.Global.AdelicFunctoriality
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped WithZero

namespace Langlands.Shimura.KottwitzLocal.RelativeCM
open KottwitzUnramified KottwitzDual
attribute [local instance] splitGeometricBaseAlgebra FrobeniusExtension.scalarAlgebra

universe u v t
variable {E : Type u} {K : Type v} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] {p l : ℕ} [Fact p.Prime]

local notation "P" => rationalPrimePlace p
local notation "V" => FinitePlacesAbove E P
local notation "W" => fun i : V => FinitePlacesAbove K (Subtype.val i)
local notation "Ev" => fun i : V => adicCompletion E (Subtype.val i)

attribute [local instance] cmCharZero cmValRel cmLocal
private local instance : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ _
private local instance : ValuativeRel (BaseField p) := FiniteCompletion.valuativeRel (rationalPrimePlace p)
private local instance : IsNonarchimedeanLocalField (BaseField p) :=
  FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
private local instance (G : PadicField.{t} p) : CharZero G.Carrier := Algebra.charZero_of_charZero (Padic p) _
private local instance : Algebra ℚ (BaseField p) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (rationalPrimePlace p)

attribute [local instance] liesOverPrime fibreTower
local notation "ChartPlaces" => FinitePlacesAbove K P
universe a
variable {A : Type a} [Ring A] [Algebra K A] [Algebra E A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {σ : SecondKindInvolution E K A} {n : ℕ} [NeZero n]
    (c : UnramifiedChart σ (rationalPrimePlace p) n)
    (hp : IsUnramifiedAt (rationalPrimePlace p) K) (D : FrobeniusExtension.{t} p l)

local notation "R" => chart E n hp D
local notation "L" => D.scalarCoordinates.L
local notation "U" => D.field.Carrier
private local instance scalarTower : IsScalarTower ℚ (BaseField p) (U) :=
  IsScalarTower.of_algebraMap_eq' D.baseMap.comp_algebraMap.symm

attribute [local instance] completionModule FrobeniusExtension.upperScalarModule
  FrobeniusExtension.tensorReduced' FrobeniusExtension.tensorArtinian'

private local instance extensionTopology : TopologicalSpace (U) := D.localData.topology
private local instance extensionValuation : ValuativeRel (U) := D.localData.valuativeRel
private local instance extensionLocal : IsNonarchimedeanLocalField (U) := D.localData.localField

private theorem smul_continuous : ContinuousSMul (BaseField p) (U) := by
  let := D.localData.moduleTopology
  apply continuousSMul_of_algebraMap
  have he : Continuous (baseFieldEquiv p) :=
    (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).symm.continuous
  exact (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap ℚ_[p] (U))).comp he

omit [NeZero n] in
theorem continuous_diagonalExtension : Continuous (diagonalExtension (E := E) (n := n) hp D) := by
  let := smul_continuous D
  let := D.scalarFinite
  apply continuous_pi
  intro i
  let f : (U) →ₐ[BaseField p] (Ev i) ⊗[BaseField p] (L) :=
    Algebra.TensorProduct.includeRight.comp D.scalarEquiv.symm.toAlgHom
  have hf : Function.Injective f := f.injective
  let (j : ChartFactors.Index ((Ev i) ⊗[BaseField p] (L))) :=
    (ChartFactors.data p ((Ev i) ⊗[BaseField p] (L)) j).topology
  exact (ChartFactors.closed_to_coordinates f hf).continuous

variable [Module.Finite ℚ A]

/-- The extension points as the subgroup with a single common multiplier. -/
def upperEquivalence : σ.rationalInvolution.Points (U) ≃ₜ* (R).Jₑ .common := by
  let B := (U) ⊗[ℚ] A
  let : TopologicalSpace B := moduleTopology (U) B
  let : IsModuleTopology (U) B := ⟨rfl⟩
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing (U) B
  let : T2Space B := (AlgebraInvolution.coordinateEquiv (U)
    (Module.finBasis ℚ A)).toHomeomorph.isEmbedding.t2Space
  let : Nontrivial (∀ i, ((R).relative i).extension.L) := by
    obtain ⟨i⟩ : Nonempty (V) := inferInstance
    obtain ⟨j⟩ : Nonempty ((R).relative i).extension.I := inferInstance
    exact nontrivial_of_ne 1 0 (fun h => one_ne_zero (α := ((R).relative i).extension.B j)
      (congrFun (congrFun h i) j))
  refine (upperProduct c hp D).localEquivalence ((R).Jₑ .common) ?_
    (continuous_diagonalExtension (E := E) (n := n) hp D)
  intro x
  change (∃ s, (R).scalarsₑ s = (R).νₑ x) ↔ _
  let e := Units.mapEquiv D.scalarEquiv.symm.toMulEquiv
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨t,rfl⟩ := e.surjective s
    exact ⟨t, fun i => congrFun hs i⟩
  · rintro ⟨s,hs⟩
    exact ⟨e s, funext hs⟩

theorem upperEquivalence_matrix (x : σ.rationalInvolution.Points (U)) (i : V) :
    (((R).relative i).upper.matrixUnit ((upperEquivalence c hp D x).val i)).val =
      upperMatrix c hp D x.val.1.val i := rfl

theorem upperEquivalence_multiplier (x : σ.rationalInvolution.Points (U)) :
    (R).νₑ (upperEquivalence c hp D x).val = (R).scalarsₑ
      (Units.map D.scalarEquiv.symm.toRingHom.toMonoidHom x.val.2) := rfl

theorem upperEquivalence_twist (x : σ.rationalInvolution.Points (U)) :
    upperEquivalence c hp D (σ.rationalInvolution.pointsMap
      (D.frobenius.toAlgHom.restrictScalars ℚ) x) =
      (R).chartTwist .common (upperEquivalence c hp D x) := by
  apply Subtype.ext
  funext i
  apply ((R).relative i).upper.matrixUnit_injective
  apply Units.ext
  exact upperMatrix_frobenius c hp D x.val.1.val i

end Langlands.Shimura.KottwitzLocal.RelativeCM
