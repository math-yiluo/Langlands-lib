import Langlands.Endoscopy.ECR.TwistedDerivative
import Langlands.Endoscopy.ECR.ConjugateOuter
import Langlands.Endoscopy.ECR.OuterTransport

/-! # Ordinary Jacquet counts and the actual twisted derivative -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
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

variable [MeasurableSpace (GeneralLinear m E.Carrier)] [BorelSpace (GeneralLinear m E.Carrier)]
    [MeasurableSpace (Product d m E.Carrier)] [BorelSpace (Product d m E.Carrier)]
    (ν : Measure (Product d m E.Carrier)) [ν.IsHaarMeasure]
    (μ : Measure (GeneralLinear m E.Carrier)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

variable [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    (hd : 0 < d) (A : SmoothRep.{0,v,w} ℂ (GeneralLinear (d+m+d) E.Carrier))
    (T : TwistedExtension (glTwist σ (d+m+d) hσ) A.representation) (hf : A.HasFiniteLength)

local notation "𝒟" => ({} : E.TopologicalData)

/-- Count an ordinary property on the normalized symmetric Jacquet module. -/
def jacquetCount (P : OccurrenceTest.{v,w} (Product d m E.Carrier)) : ℂ :=
  (P.counter ν).eval (Character.distribution ν (jacquet hd 𝒟 A).representation
    (jacquet_admissible hd 𝒟 A hf))

/-- Expansion with the actual conjugate smooth contragredient on the last block. -/
theorem derivative_dual_series {f q} (s : Series (jacquet hd 𝒟 A)
    (jacquetExtension hd 𝒟 σ hσ hc A T) f q) :
    let e := pinnedDualEquiv σ hσ τ hd ha hi
    let h := outer_properties σ hσ hc τ ha hi
    derivative σ hσ hc τ ha hi ν μ hd A T hf =
      (Selection.ofFixed (dualFlip σ hσ e) (isAdmissible_of_equiv (outerEquiv σ hσ e) h.1)
        (CyclicExtraction.irreducible_of_equiv (outerEquiv σ hσ e) h.2) f).value μ := by
  let j := outerEquiv σ hσ (pinnedDualEquiv σ hσ τ hd ha hi)
  let J := (selector.{u,v,w,r} σ hσ hc τ ha hi ν μ).changeOuter j
  exact J.apply_series s (jacquet_admissible hd 𝒟 A hf)

/-- Absence of the prescribed ordinary outer pair makes the twisted derivative vanish. -/
theorem derivative_zero (h : jacquetCount ν hd A hf
    (outerType (GeneralLinear m E.Carrier) (external τ (conjugateDual σ τ))) = 0) :
    derivative σ hσ hc τ ha hi ν μ hd A T hf = 0 := by
  let j := outerEquiv σ hσ (pinnedDualEquiv σ hσ τ hd ha hi)
  let J := (selector.{u,v,w,r} σ hσ hc τ ha hi ν μ).changeOuter j
  exact J.zero_of_count (B := jacquet hd 𝒟 A) (jacquetExtension hd 𝒟 σ hσ hc A T)
    (jacquet_admissible hd 𝒟 A hf) (jacquet_finite hd 𝒟 A hf) (counter _ ν) h

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (GeneralLinear m E.Carrier) W}
    (V : TwistedExtension (glTwist σ m hσ) π) (hπ : IsAdmissible π) (hiπ : π.IsIrreducible)

include hiπ in
/-- At ordinary multiplicity one the refined test determines the middle character up to sign. -/
theorem derivative_signed (h : jacquetCount ν hd A hf
    (outerType (GeneralLinear m E.Carrier) (external τ (conjugateDual σ τ))) = 1)
    (h' : jacquetCount ν hd A hf (middleType (external τ (conjugateDual σ τ)) π) ≠ 0) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ derivative σ hσ hc τ ha hi ν μ hd A T hf =
      ε • twistedDistribution μ π hπ V.op.toLinearMap := by
  let j := outerEquiv σ hσ (pinnedDualEquiv σ hσ τ hd ha hi)
  let J := (selector.{u,v,w,r} σ hσ hc τ ha hi ν μ).changeOuter j
  exact J.signed_of_counts (B := jacquet hd 𝒟 A) (jacquetExtension hd 𝒟 σ hσ hc A T)
    (jacquet_admissible hd 𝒟 A hf) (jacquet_finite hd 𝒟 A hf) (counter _ ν)
    V hπ hiπ (counter _ ν) h h'

end Langlands.Endoscopy.ECR.SymmetricBlocks
