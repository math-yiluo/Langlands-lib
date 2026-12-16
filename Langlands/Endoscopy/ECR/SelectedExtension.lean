import Langlands.Endoscopy.ECR.OrdinaryDerivative

/-! # Realizing the twisted derivative on a specified ordinary irreducible -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open MeasureTheory HarmonicAnalysis BaseChange
universe a b c j k l i t u v w r

namespace Selection.Single
variable {H : Type a} {K : Type b} [Group H] [Group K] [TopologicalSpace H] [TopologicalSpace K]
    {α : MulAut H} {β : MulAut K} {B : Selection.{a,b,c,j,k,l,i} α β}
    {W : Type t} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ K W} (m : B.Single π)

/-- The involution carried by the selected multiplicity space, transported to the specified model. -/
def extension : TwistedExtension β π :=
  ((B.parts m.index).T.middle B.A).transport m.equiv.symm

variable [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K] [TotallyDisconnectedSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

theorem value_extension (hp : IsAdmissible π) :
    B.value μ = twistedDistribution μ π hp m.extension.op.toLinearMap := by
  rw [m.value_eq μ]
  let T := (B.parts m.index).T.middle B.A
  have h (x) : m.equiv.symm (T.op x) = (1 : ℂ) • m.extension.op (m.equiv.symm x) := by
    rw [one_smul]
    change _ = m.equiv.symm (T.op (m.equiv.symm.symm (m.equiv.symm x)))
    rw [Representation.Equiv.symm_apply_apply]
  exact (T.trace_scale m.extension m.equiv.symm μ
    ((B.parts m.index).admissible B.adm B.simple) hp h).trans (one_smul _ _)

end Selection.Single

namespace SymmetricBlocks
open GeneralLinear OrdinarySelection OccurrenceTest MixedProductTensor TwistedExtension
open SmoothRep.FiniteLengthGrothendieckGroup
open scoped Classical

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {d m : ℕ} {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible)
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    (hd : 0 < d) (A : SmoothRep.{0,v,w} ℂ (GeneralLinear (d+m+d) E.Carrier))
    (T : TwistedExtension (glTwist σ (d+m+d) hσ) A.representation) (hf : A.HasFiniteLength)
    [MeasurableSpace (Product d m E.Carrier)] [BorelSpace (Product d m E.Carrier)]
    [MeasurableSpace (GeneralLinear m E.Carrier)] [BorelSpace (GeneralLinear m E.Carrier)]

local notation "𝒟" => ({} : E.TopologicalData)
local notation "Ω" => external τ (conjugateDual σ τ)
local notation "M" => GeneralLinear m E.Carrier

/-- An ordinary derivative of multiplicity one yields a single extension valid simultaneously
for all choices of the two measures. -/
theorem exists_extension_of_ordinary_simple (Y : Simple.{v,w} M)
    (h : ordinaryDerivative (E := E) σ τ hd m (ofRepresentation A hf) = simpleClass Y) :
    ∃ V : TwistedExtension (glTwist σ m hσ) Y.obj.representation,
      ∀ (ν : Measure (Product d m E.Carrier)) [ν.IsHaarMeasure]
        (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant],
        derivative σ hσ hc τ ha hi ν μ hd A T hf =
          twistedDistribution μ Y.obj.representation Y.property.2 V.op.toLinearMap := by
  let ν₀ : Measure (Product d m E.Carrier) := Measure.haar
  have : ν₀.IsHaarMeasure := by unfold ν₀; infer_instance
  obtain ⟨f,q,s⟩ := (jacquetExtension hd 𝒟 σ hσ hc A T).exists_series (B := jacquet hd 𝒟 A)
    (jacquet_admissible hd 𝒟 A hf) (jacquet_finite hd 𝒟 A hf)
  have ho : jacquetCount ν₀ hd A hf (outerType M Ω) = 1 := by
    rw [outerCount_eq σ hσ hc τ ha hi, h, total_simple, Int.cast_one]
  have hm : jacquetCount ν₀ hd A hf (middleType Ω Y.obj.representation) ≠ 0 := by
    rw [middleCount_eq σ hσ hc τ ha hi hd A hf ν₀ _ Y.property.1, h, specific_simple,
      ite_eq_left (show Nonempty (Y.obj.representation.Equiv Y.obj.representation) from
        ⟨Representation.Equiv.refl _⟩), Int.cast_one]
    exact one_ne_zero
  let e := pinnedDualEquiv σ hσ τ hd ha hi
  have hp := dualOuter_properties (E := E) σ hσ hc τ ha hi hd
  let b := Selection.singleOfCounts (dualFlip σ hσ e) hp.1 hp.2 s (jacquet_admissible hd 𝒟 A hf)
    (counter _ ν₀) (π := Y.obj.representation) Y.property.1 (counter _ ν₀) ho hm
  refine ⟨b.extension, ?_⟩
  intro ν _ μ _ _
  exact (derivative_dual_series σ hσ hc τ ha hi ν μ hd A T hf s).trans (b.value_extension μ Y.property.2)

end SymmetricBlocks
end Langlands.Endoscopy.ECR
