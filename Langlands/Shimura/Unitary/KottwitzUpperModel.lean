import Langlands.Shimura.Unitary.KottwitzCoefficientTensor
import Langlands.BaseChange.Unitary.SimilitudeQuadraticExtension

/-! # The extended unitary model in relative tensor coordinates -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6000

open NumberField Langlands.BaseChange Langlands.BaseChange.Unitary Langlands.Global
open Langlands.Global.AdelicFunctoriality
open scoped TensorProduct

namespace Langlands.Shimura.KottwitzLocal
open KottwitzUnramified KottwitzDual

attribute [local instance] splitGeometricBaseAlgebra FrobeniusExtension.scalarAlgebra
open _root_.Topology ChartFactors

variable {p l n : ℕ} [Fact p.Prime]

namespace ChartFactors

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra (BaseField p) A]
    [Algebra (BaseField p) B] [Module.Finite (BaseField p) A] [Module.Finite (BaseField p) B]
    [IsArtinianRing B] [IsReduced B]

def algebraCoordinates (p : ℕ) [Fact p.Prime] (B : Type*) [CommRing B] [Algebra (BaseField p) B]
    [IsArtinianRing B] [IsReduced B] : B ≃ₐ[BaseField p] ∀ i : Index B, FieldAt B i where
  toRingEquiv := coordinates B
  commutes' _ := rfl

theorem closed_to_coordinates [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    [ContinuousSMul (BaseField p) A] (f : A →ₐ[BaseField p] B) (hf : Function.Injective f) :
    letI (i : Index B) := (data p B i).topology
    IsClosedEmbedding (fun x => coordinates B (f x)) := by
  let (i : Index B) := (data p B i).topology
  let (i : Index B) := (data p B i).valuativeRel
  let (i : Index B) := (data p B i).localField
  let (i : Index B) := chartFactorData_module p (FieldAt B i)
  let : NontriviallyNormedField (BaseField p) :=
    Langlands.Global.AdelicSpaceLocalFields.normedField (𝓞 ℚ) ℚ (rationalPrimePlace p)
  exact LinearMap.isClosedEmbedding_of_injective
    (f := ((algebraCoordinates p B).toAlgHom.comp f).toLinearMap)
    (LinearMap.ker_eq_bot.mpr ((coordinates B).injective.comp hf))

theorem closed_between_coordinates [IsArtinianRing A] [IsReduced A]
    (f : A →ₐ[BaseField p] B) (hf : Function.Injective f) :
    letI (i : Index A) := (data p A i).topology
    letI (i : Index B) := (data p B i).topology
    IsClosedEmbedding (fun x => coordinates B (f ((coordinates A).symm x))) := by
  let (i : Index A) := (data p A i).topology
  let (i : Index A) := (data p A i).valuativeRel
  let (i : Index A) := (data p A i).localField
  let (i : Index A) := chartFactorData_module p (FieldAt A i)
  exact closed_to_coordinates (f.comp (algebraCoordinates p A).symm.toAlgHom)
    (hf.comp (coordinates A).symm.injective)

end ChartFactors

namespace FrobeniusExtension
universe u v w
variable (D : FrobeniusExtension.{v} p l) {F : Type u} [Field F] [CharZero F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] [Algebra (BaseField p) F]
    [Module.Finite (BaseField p) F] [IsModuleTopology (BaseField p) F] (hF : InertiaFixed p F)

local instance : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ _
local instance : ValuativeRel (BaseField p) := FiniteCompletion.valuativeRel (rationalPrimePlace p)
local instance : IsNonarchimedeanLocalField (BaseField p) :=
  FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
local instance (G : PadicField.{v} p) : CharZero G.Carrier := Algebra.charZero_of_charZero (Padic p) _
local instance : Algebra ℚ (BaseField p) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (rationalPrimePlace p)

local notation "L" => D.scalarCoordinates.L
local notation "R" => F ⊗[BaseField p] (L)

local instance upperScalarModule : Module.Finite (BaseField p) (L) := D.scalarGenerator_cyclic.1
local instance tensorReduced' : IsReduced (R) := (D.tensor_cyclic (F := F)).2.2.1
local instance tensorArtinian' : IsArtinianRing (R) := IsArtinianRing.of_finite (BaseField p) _

variable (Q : QuadraticUnitaryCoordinates.{w,w} F n) [∀ i, Algebra (BaseField p) (Q.U.B i)]
    [∀ i, IsScalarTower (BaseField p) F (Q.U.B i)] [∀ i, Module.Finite (BaseField p) (Q.U.B i)]
    (hB : ∀ i, InertiaFixed p (Q.U.B i))

local notation "M" => Q.U.Coefficients
local notation "N" => (M) ⊗[BaseField p] (L)

local instance upperReduced : IsReduced (N) := by
  let : Algebra.FormallyEtale (BaseField p) (M) :=
    (Algebra.FormallyEtale.pi_iff Q.U.B).mpr fun i => Algebra.FormallyEtale.of_isSeparable _ _
  let : Algebra.FormallyEtale (BaseField p) (L) := D.scalarGenerator_cyclic.formallyEtale
  let : Algebra.FormallyUnramified (BaseField p) (N) :=
    Algebra.FormallyUnramified.comp (BaseField p) (M) (N)
  exact Algebra.FormallyUnramified.isReduced_of_field (BaseField p) (N)

local instance upperArtinian : IsArtinianRing (N) := IsArtinianRing.of_finite (BaseField p) _

local notation "τ" => CoefficientTensor.involution (BaseField p) (L) Q.σ
local notation "φ" => (Algebra.TensorProduct.includeLeft : (M) →ₐ[BaseField p] (N))

omit [Module.Finite (BaseField p) F] [IsModuleTopology (BaseField p) F]
    [∀ i, Module.Finite (BaseField p) (Q.U.B i)] in
theorem upper_involution_extend (x : M) : (τ) ((φ) x) = (φ) (Q.U.coefficientConjugation x) := by
  rw [← Q.conjugation]
  rfl

abbrev upperUnitary (hB : ∀ i, InertiaFixed p (Q.U.B i)) : UnramifiedUnitaryDatum.{max w v,max w v} n :=
  ChartFactors.unitary ((InertiaFixed.pi hB).tensor D.scalar_inertia) (τ)
    (CoefficientTensor.involutive Q.σ Q.σ_involutive) Q.U (φ).toRingHom (D.upper_involution_extend Q)

local notation "ιₛ" => CoefficientTensor.scalar (BaseField p) F (M) (L)

/-- The multiplier map is scalar extension on the left tensor factor. -/
def upperScalar (hF : InertiaFixed p F) (hB : ∀ i, InertiaFixed p (Q.U.B i)) :
    (D.relativeScalars hF).L →+* (D.upperUnitary Q hB).Coefficients :=
  (coordinates (N)).toRingHom.comp
    ((ιₛ).toRingHom.comp (D.relativeTensor hF).symm.toAlgHom.toRingHom)

theorem upper_fixed (x : (D.upperUnitary Q hB).Coefficients) :
    (D.upperUnitary Q hB).coefficientConjugation x = x ↔ x ∈ Set.range (D.upperScalar Q hF hB) := by
  obtain ⟨y, rfl⟩ := (coordinates (N)).surjective x
  change coordinates (N) ((τ) y) = coordinates (N) y ↔ _
  rw [(coordinates (N)).injective.eq_iff, CoefficientTensor.fixed_iff Q.σ Q.cyclic]
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨D.relativeTensor hF s, ?_⟩
    change coordinates (N) ((ιₛ) ((D.relativeTensor hF).symm (D.relativeTensor hF s))) = _
    rw [AlgEquiv.symm_apply_apply]
  · rintro ⟨s,hs⟩
    exact ⟨(D.relativeTensor hF).symm s, (coordinates (N)).injective hs⟩

local instance relativeTopology (hF : InertiaFixed p F) : TopologicalSpace (D.relativeScalars hF).L := by
  let (i : Index (R)) := (data p (R) i).topology
  exact inferInstanceAs (TopologicalSpace (∀ i : Index (R), FieldAt (R) i))

/-- Standard form and scalar coordinates on the extended coefficient fields. -/
abbrev upperModel (hF : InertiaFixed p F) (hB : ∀ i, InertiaFixed p (Q.U.B i)) :
    SimilitudeModel.{max w v,max w v} (D.relativeScalars hF).L n where
  unitary := D.upperUnitary Q hB
  scalar := D.upperScalar Q hF hB
  scalar_closedEmbedding := closed_between_coordinates (ιₛ) CoefficientTensor.scalar_injective
  fixedCoefficients := D.upper_fixed hF Q hB
  standardForm w i j := by
    change ((if i.rev = j then 1 else 0 : (data p (N) w).Integers) : FieldAt (N) w) = _
    split_ifs <;> simp

end FrobeniusExtension
end Langlands.Shimura.KottwitzLocal
