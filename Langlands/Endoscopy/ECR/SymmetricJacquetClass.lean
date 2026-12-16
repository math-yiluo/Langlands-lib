import Langlands.Endoscopy.ECR.DerivativeCounts
import Langlands.Endoscopy.ECR.IntegralOccurrence
import Langlands.Representation.Parabolic.FiniteLengthGrothendieckProof
import Langlands.Representation.CuspidalSupport.JacquetVanishingSubgroups
import Langlands.Representation.CuspidalSupport.CuspidalTensorProof

/-! # The symmetric Jacquet class and supercuspidal vanishing -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open SmoothRep.FiniteLengthGrothendieckGroup
open OccurrenceTest MixedProductTensor
open GeneralLinear MeasureTheory BaseChange HarmonicAnalysis TwistedExtension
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

variable [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    (hd : 0 < d) (A : SmoothRep.{0,v,w} ℂ (GeneralLinear (d+m+d) E.Carrier))
    (T : TwistedExtension (glTwist σ (d+m+d) hσ) A.representation) (hf : A.HasFiniteLength)

local notation "𝒟" => ({} : E.TopologicalData)

/-- Normalized Jacquet restriction followed by the change to symmetric coordinates. -/
def jacquetK0 (hd : 0 < d) (m : ℕ) (D : E.TopologicalData) : letI := D.topology
    SmoothRep.FiniteLengthGrothendieckGroup.{0,v,w} ℂ (GeneralLinear (d+m+d) E.Carrier) →ₗ[ℤ]
      SmoothRep.FiniteLengthGrothendieckGroup.{0,v,w} ℂ (Product d m E.Carrier) :=
  letI := D.topology
  (pullback (continuousCoordinates hd E.Carrier m).symm).comp
    (SmoothRep.FiniteLengthGrothendieckGroup.map (D.normalizedJacquetFunctor (blocks hd m))
      ((Parabolic.normalizedParabolicFiniteLength E D).2 _ (blocks hd m))
      (Parabolic.FiniteLengthGrothendieckAssembly.normalizedJacquetFunctor_preservesShortExact
        E D (blocks hd m)))

theorem jacquetK0_class : jacquetK0 hd m 𝒟 (ofRepresentation A hf) =
    ofRepresentation (jacquet hd 𝒟 A) (jacquet_finite hd 𝒟 A hf) := by
  erw [jacquetK0, LinearMap.comp_apply, map_ofRepresentation]
  exact pullback_ofRepresentation (continuousCoordinates hd E.Carrier m).symm _ _
    (jacquet_finite hd 𝒟 A hf)

theorem parabolic_proper (K : Type*) [Field K] (m : ℕ) : (blocks hd m).parabolic K ≠ ⊤ := by
  intro h
  have hs := CuspidalSupport.block_indices_subsingleton_of_parabolic_eq_top (blocks hd m) h
  cases m with
  | zero => exact (by decide : (0 : Fin 2) ≠ 1) (hs.elim 0 1)
  | succ m => exact (by decide : (0 : Fin 3) ≠ 1) (hs.elim 0 1)

theorem jacquet_subsingleton (h : IsSupercuspidal A.representation) :
    Subsingleton (jacquet hd 𝒟 A) := by
  have hj := h.2 _ (parabolic_proper hd E.Carrier m) 1
  rw [CuspidalSupport.conjugateUnipotent_one] at hj
  exact ((blocks hd m).jacquetModuleEquiv A.representation).injective.subsingleton

theorem jacquetK0_supercuspidal (h : IsSupercuspidal A.representation) :
    jacquetK0 hd m 𝒟 (ofRepresentation A hf) = 0 := by
  rw [jacquetK0_class]
  have := jacquet_subsingleton hd A h
  exact SmoothRep.IrreducibleGrothendieckProof.ofRepresentation_eq_zero_of_subsingleton _ _

variable [MeasurableSpace (Product d m E.Carrier)] [BorelSpace (Product d m E.Carrier)]
    (ν : Measure (Product d m E.Carrier)) [ν.IsHaarMeasure]

/-- Ordinary Jacquet counts may be calculated entirely on exact classes. -/
theorem jacquetCount_eq (P : OccurrenceTest.{v,w} (Product d m E.Carrier)) :
    jacquetCount ν hd A hf P = ↑(P.onK0 (jacquetK0 hd m 𝒟 (ofRepresentation A hf))) := by
  rw [jacquetK0_class]
  exact (P.counter ν).eval_eq_onK0 (A := jacquet hd 𝒟 A) (jacquet_admissible hd 𝒟 A hf)
    (jacquet_finite hd 𝒟 A hf)

theorem jacquetCount_supercuspidal (h : IsSupercuspidal A.representation)
    (P : OccurrenceTest.{v,w} (Product d m E.Carrier)) : jacquetCount ν hd A hf P = 0 := by
  rw [jacquetCount_eq, jacquetK0_supercuspidal hd A hf h, map_zero, Int.cast_zero]

variable [MeasurableSpace (GeneralLinear m E.Carrier)] [BorelSpace (GeneralLinear m E.Carrier)]
    (μ : Measure (GeneralLinear m E.Carrier)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-- Every positive-rank twisted derivative of a supercuspidal input vanishes. -/
theorem derivative_supercuspidal (h : IsSupercuspidal A.representation) :
    derivative σ hσ hc τ ha hi ν μ hd A T hf = 0 :=
  derivative_zero σ hσ hc τ ha hi ν μ hd A T hf (jacquetCount_supercuspidal hd A hf ν h _)

end Langlands.Endoscopy.ECR.SymmetricBlocks
