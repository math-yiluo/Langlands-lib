import Langlands.Endoscopy.ECR.SymmetricJacquet
import Langlands.Endoscopy.ECR.CountedFactor
import Langlands.Representation.Smooth.Factorization.TwoFactorExternalTensorProof
import Langlands.Group.GL.LocalFieldTopology

/-! # The twisted derivative for a symmetric standard parabolic -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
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

include hc ha hi in
/-- Both prescribed outer factors are irreducible admissible, as is their external tensor. -/
theorem outer_properties : IsAdmissible (outer (glTwist σ d hσ) τ) ∧
    (outer (glTwist σ d hσ) τ).IsIrreducible := by
  let e := glTwistContinuous σ d hσ hc
  have h := admissibleExternalTensor _ _ _ _ τ (τ.comp e.toMonoidHom) ha
    (isAdmissible_comp_continuousMulEquiv τ e ha)
  exact ⟨h.1,h.2 hi ((isIrreducible_comp_continuousMulEquiv_iff τ e).mpr hi)⟩

variable [MeasurableSpace (GeneralLinear m E.Carrier)] [BorelSpace (GeneralLinear m E.Carrier)]
    [MeasurableSpace (Product d m E.Carrier)] [BorelSpace (Product d m E.Carrier)]
    (ν : Measure (Product d m E.Carrier)) [ν.IsHaarMeasure]
    (μ : Measure (GeneralLinear m E.Carrier)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-- Select the type τ on the first block and its pinned transform on the last. -/
def selector : Selector.{v,v,w,w,w,r} (glTwist σ m hσ) ν μ (flip (glTwist σ d hσ) τ)
    (outer_properties σ hσ hc τ ha hi).1 (outer_properties σ hσ hc τ ha hi).2 :=
  Selector.ofInvolution _ _ _ _ _ _ (continuous_productTwist σ hσ hc d m)
    (productTwist_involutive σ hσ d m)

variable [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    (hd : 0 < d) (A : SmoothRep.{0,v,w} ℂ (GeneralLinear (d+m+d) E.Carrier))
    (T : TwistedExtension (glTwist σ (d+m+d) hσ) A.representation) (hf : A.HasFiniteLength)

local notation "𝒟" => ({} : E.TopologicalData)

/-- The selected twisted distribution on the middle general linear group. -/
def derivative : Distribution (GeneralLinear m E.Carrier) :=
  (selector.{u,v,w,r} σ hσ hc τ ha hi ν μ).eval
    (twistedDistribution ν (jacquet hd 𝒟 A).representation (jacquet_admissible hd 𝒟 A hf)
      (jacquetExtension hd 𝒟 σ hσ hc A T).op.toLinearMap)

/-- Every fixed-step expansion of this Jacquet module computes the same derivative. -/
theorem derivative_series {f q} (s : Series (jacquet hd 𝒟 A)
    (jacquetExtension hd 𝒟 σ hσ hc A T) f q) :
    derivative σ hσ hc τ ha hi ν μ hd A T hf =
      (Selection.ofFixed (flip (glTwist σ d hσ) τ) (outer_properties σ hσ hc τ ha hi).1
        (outer_properties σ hσ hc τ ha hi).2 f).value μ := by
  exact (selector.{u,v,w,r} σ hσ hc τ ha hi ν μ).apply_series s (jacquet_admissible hd 𝒟 A hf)

/-- The auxiliary Haar measure on the whole Levi disappears in the series calculation. -/
theorem derivative_independent (ν' : Measure (Product d m E.Carrier)) [ν'.IsHaarMeasure] :
    derivative σ hσ hc τ ha hi ν μ hd A T hf = derivative σ hσ hc τ ha hi ν' μ hd A T hf := by
  obtain ⟨f,q,s⟩ := (jacquetExtension hd 𝒟 σ hσ hc A T).exists_series (B := jacquet hd 𝒟 A)
    (jacquet_admissible hd 𝒟 A hf) (jacquet_finite hd 𝒟 A hf)
  rw [derivative_series σ hσ hc τ ha hi ν μ hd A T hf s,
    derivative_series σ hσ hc τ ha hi ν' μ hd A T hf s]

end Langlands.Endoscopy.ECR.SymmetricBlocks
