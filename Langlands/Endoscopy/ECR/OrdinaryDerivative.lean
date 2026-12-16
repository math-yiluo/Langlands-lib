import Langlands.Endoscopy.ECR.SymmetricJacquetClass
import Langlands.Endoscopy.ECR.SelectionExpansion

/-! # Comparing twisted and ordinary symmetric derivatives -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open SmoothRep.FiniteLengthGrothendieckGroup
open OrdinarySelection OccurrenceTest MixedProductTensor
open GeneralLinear MeasureTheory BaseChange HarmonicAnalysis TwistedExtension
open scoped Classical
universe u v w r

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {d m : ℕ} {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible)

local notation "Ω" => external τ (conjugateDual σ τ)

include hσ hc ha hi in
theorem dualOuter_properties (hd : 0 < d) : IsAdmissible Ω ∧ (Ω).IsIrreducible := by
  let e := outerEquiv σ hσ (pinnedDualEquiv σ hσ τ hd ha hi)
  have h := outer_properties σ hσ hc τ ha hi
  exact ⟨isAdmissible_of_equiv e h.1,CyclicExtraction.irreducible_of_equiv e h.2⟩

variable [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    (hd : 0 < d) (A : SmoothRep.{0,v,w} ℂ (GeneralLinear (d+m+d) E.Carrier))
    (T : TwistedExtension (glTwist σ (d+m+d) hσ) A.representation) (hf : A.HasFiniteLength)

local notation "𝒟" => ({} : E.TopologicalData)

/-- Take the normalized symmetric Jacquet class and retain the middle classes
with the specified outer pair, counting ordinary multiplicities. -/
def ordinaryDerivative (m : ℕ) :
    SmoothRep.FiniteLengthGrothendieckGroup.{0,v,w} ℂ (GeneralLinear (d+m+d) E.Carrier) →ₗ[ℤ]
      SmoothRep.FiniteLengthGrothendieckGroup.{0,v,w} ℂ (GeneralLinear m E.Carrier) :=
  (project Ω _).comp (jacquetK0 hd m 𝒟)

local notation "Δ" => ordinaryDerivative (E := E) σ τ hd m (ofRepresentation A hf)
local notation "G" => GeneralLinear d E.Carrier
local notation "M" => GeneralLinear m E.Carrier

include hσ hc ha hi in
/-- A formula for any finite expansion of the symmetric Jacquet class into simple tensors. -/
theorem ordinaryDerivative_sum {ι : Type*} (s : Finset ι) (X : ι → Simple.{v,w} (G × G))
    (Y : ι → Simple.{v,w} M) (h : jacquetK0 hd m 𝒟 (ofRepresentation A hf) =
      ∑ i ∈ s, simpleClass (pair (X i) (Y i))) :
    Δ = ∑ i ∈ s with Nonempty ((Ω).Equiv (X i).obj.representation), simpleClass (Y i) := by
  have hp := dualOuter_properties (E := E) σ hσ hc τ ha hi hd
  rw [ordinaryDerivative, LinearMap.comp_apply, h, project_sum Ω hp.1 hp.2]

include hσ hc ha hi in
theorem ordinaryDerivative_expansion : ∃ n : ℕ, ∃ (X : Fin n → Simple.{v,w} (G × G))
    (Y : Fin n → Simple.{v,w} M),
      jacquetK0 hd m 𝒟 (ofRepresentation A hf) = ∑ i, simpleClass (pair (X i) (Y i)) ∧
      Δ = ∑ i with Nonempty ((Ω).Equiv (X i).obj.representation), simpleClass (Y i) := by
  obtain ⟨n,X,Y,h⟩ := pairExpansion (A := jacquet hd 𝒟 A) (jacquet_admissible hd 𝒟 A hf)
    (jacquet_finite hd 𝒟 A hf)
  have hh := (jacquetK0_class hd A hf).trans h
  exact ⟨n,X,Y,hh,ordinaryDerivative_sum σ hσ hc τ ha hi hd A hf _ X Y hh⟩

variable [MeasurableSpace (Product d m E.Carrier)] [BorelSpace (Product d m E.Carrier)]
    (ν : Measure (Product d m E.Carrier)) [ν.IsHaarMeasure]

include hσ hc ha hi in
theorem outerCount_eq : jacquetCount ν hd A hf (outerType M Ω) = ↑((total M).onK0 Δ) := by
  have hp := dualOuter_properties (E := E) σ hσ hc τ ha hi hd
  rw [jacquetCount_eq, ordinaryDerivative, LinearMap.comp_apply, jacquetK0_class]
  exact congrArg (Int.cast (R := ℂ)) (outer_count Ω hp.1 hp.2 (A := jacquet hd 𝒟 A)
    (jacquet_admissible hd 𝒟 A hf) (jacquet_finite hd 𝒟 A hf))

include hσ hc ha hi in
theorem middleCount_eq {W : Type*} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ M W)
    (hπ : π.IsIrreducible) : jacquetCount ν hd A hf (middleType Ω π) = ↑((specific π).onK0 Δ) := by
  have hp := dualOuter_properties (E := E) σ hσ hc τ ha hi hd
  rw [jacquetCount_eq, ordinaryDerivative, LinearMap.comp_apply, jacquetK0_class]
  exact congrArg (Int.cast (R := ℂ)) (counts Ω π hp.1 hp.2 hπ (A := jacquet hd 𝒟 A)
    (jacquet_admissible hd 𝒟 A hf) (jacquet_finite hd 𝒟 A hf)).2

variable [MeasurableSpace (GeneralLinear m E.Carrier)] [BorelSpace (GeneralLinear m E.Carrier)]
    (μ : Measure (GeneralLinear m E.Carrier)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

theorem derivative_of_ordinary_zero (h : Δ = 0) : derivative σ hσ hc τ ha hi ν μ hd A T hf = 0 := by
  apply derivative_zero
  rw [outerCount_eq σ hσ hc τ ha hi, h, map_zero, Int.cast_zero]

/-- If the ordinary derivative is one irreducible class, the twisted derivative is its
chosen twisted character up to a sign. -/
theorem derivative_of_ordinary_simple (Y : Simple.{v,w} M)
    (V : TwistedExtension (glTwist σ m hσ) Y.obj.representation) (h : Δ = simpleClass Y) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ derivative σ hσ hc τ ha hi ν μ hd A T hf =
      ε • twistedDistribution μ Y.obj.representation Y.property.2 V.op.toLinearMap := by
  apply derivative_signed σ hσ hc τ ha hi ν μ hd A T hf V Y.property.2 Y.property.1
  · rw [outerCount_eq σ hσ hc τ ha hi, h, total_simple, Int.cast_one]
  · rw [middleCount_eq σ hσ hc τ ha hi hd A hf ν _ Y.property.1, h, specific_simple,
      ite_eq_left (show Nonempty (Y.obj.representation.Equiv Y.obj.representation) from
        ⟨Representation.Equiv.refl _⟩), Int.cast_one]
    exact one_ne_zero

end Langlands.Endoscopy.ECR.SymmetricBlocks
