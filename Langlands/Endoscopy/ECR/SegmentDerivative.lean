import Langlands.Endoscopy.ECR.SelectedExtension
import Langlands.Endoscopy.ECR.SegmentModel

/-! # The one-step twisted derivative of a segment quotient -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear MeasureTheory HarmonicAnalysis BaseChange OrdinarySelection MixedProductTensor
open SmoothRep.FiniteLengthGrothendieckGroup
open scoped Classical
universe u v w r

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {d m : ℕ} {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible) (hd : 0 < d)

local notation "𝒟" => ({} : E.TopologicalData)
local notation "Ω" => external τ (conjugateDual σ τ)
local notation "G" => GeneralLinear d E.Carrier
local notation "M" => GeneralLinear m E.Carrier

/-- A factorization of the entire symmetric Jacquet module as one admissible simple pair. -/
structure JacquetPair (hd : 0 < d) (A : SmoothRep.{0,v,w} ℂ (GeneralLinear (d+m+d) E.Carrier)) where
  outer : Simple.{v,w} (G × G)
  middle : Simple.{v,w} M
  equiv : (jacquet hd 𝒟 A).representation.Equiv (pair outer middle).obj.representation

variable {A : SmoothRep.{0,v,w} ℂ (GeneralLinear (d+m+d) E.Carrier)} (hf : A.HasFiniteLength)

include hf in
theorem pair_of_simple (h : (jacquet hd 𝒟 A).IsIrreducible) : Nonempty (JacquetPair hd A) := by
  obtain ⟨X,Y,⟨e⟩⟩ := factor (show Simple.{v,w} ((G × G) × M) from
    ⟨jacquet hd 𝒟 A,h,jacquet_admissible hd 𝒟 A hf⟩)
  exact ⟨⟨X,Y,e⟩⟩

variable {hd} (B : JacquetPair hd A)

theorem JacquetPair.exactClass : jacquetK0 hd m 𝒟 (ofRepresentation A hf) =
    simpleClass (pair B.outer B.middle) := by
  rw [jacquetK0_class]
  exact ofRepresentation_eq_of_equiv _ _ B.equiv

include hσ hc ha hi in
theorem JacquetPair.ordinary : ordinaryDerivative (E := E) σ τ hd m (ofRepresentation A hf) =
    if Nonempty ((Ω).Equiv B.outer.obj.representation) then simpleClass B.middle else 0 := by
  have hp := dualOuter_properties (E := E) σ hσ hc τ ha hi hd
  rw [ordinaryDerivative, LinearMap.comp_apply, B.exactClass hf, project_pair Ω hp.1 hp.2]

variable (hd) {U : SmoothRep.{0,v,max v w} ℂ (GeneralLinear (d+m+d) E.Carrier)}
    (J : SegmentModel.{v,w} ({} : E.TopologicalData) U)

local notation "Δ" => ordinaryDerivative (E := E) σ τ hd m (ofRepresentation U J.finite)

include hσ hc ha hi in
/-- In the nonzero case the derivative is the class of the actual middle factor. -/
theorem SegmentModel.ordinary : Δ = 0 ∨ (J.seg.rank ∣ d ∧ J.seg.rank ∣ m ∧
    ∃ B : JacquetPair hd U, Nonempty ((Ω).Equiv B.outer.obj.representation) ∧
      Δ = simpleClass B.middle) := by
  rcases J.symmetric hd with hz | ⟨hs,hdv,hmv⟩
  · left
    rw [ordinaryDerivative, LinearMap.comp_apply, jacquetK0_class,
      SmoothRep.IrreducibleGrothendieckProof.ofRepresentation_eq_zero_of_subsingleton, map_zero]
  obtain ⟨B⟩ := pair_of_simple hd J.finite hs
  have hb := B.ordinary σ hσ hc τ ha hi J.finite
  by_cases he : Nonempty ((Ω).Equiv B.outer.obj.representation)
  · exact Or.inr ⟨hdv,hmv,B,he,hb.trans (ite_eq_left he)⟩
  · exact Or.inl (hb.trans (ite_eq_right he))

variable [MeasurableSpace (Product d m E.Carrier)] [BorelSpace (Product d m E.Carrier)]
    [MeasurableSpace (GeneralLinear m E.Carrier)] [BorelSpace (GeneralLinear m E.Carrier)]
    (T : TwistedExtension (glTwist σ (d+m+d) hσ) U.representation)

/-- A single segment quotient gives either vanishing or an actual extension of the
irreducible middle factor, simultaneously for all measures. -/
theorem SegmentModel.twisted :
    (Δ = 0 ∧ ∀ (ν : Measure (Product d m E.Carrier)) [ν.IsHaarMeasure]
      (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant],
        derivative σ hσ hc τ ha hi ν μ hd U T J.finite = 0) ∨
    (J.seg.rank ∣ d ∧ J.seg.rank ∣ m ∧ ∃ B : JacquetPair hd U,
      Nonempty ((Ω).Equiv B.outer.obj.representation) ∧ Δ = simpleClass B.middle ∧
      ∃ V : TwistedExtension (glTwist σ m hσ) B.middle.obj.representation,
        ∀ (ν : Measure (Product d m E.Carrier)) [ν.IsHaarMeasure]
          (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant],
          derivative σ hσ hc τ ha hi ν μ hd U T J.finite =
            twistedDistribution μ B.middle.obj.representation B.middle.property.2 V.op.toLinearMap) := by
  rcases J.ordinary σ hσ hc τ ha hi hd with h | ⟨hdv,hmv,B,he,h⟩
  · exact Or.inl ⟨h, fun ν _ μ _ _ => derivative_of_ordinary_zero σ hσ hc τ ha hi hd U T J.finite ν μ h⟩
  exact Or.inr ⟨hdv,hmv,B,he,h,
    exists_extension_of_ordinary_simple σ hσ hc τ ha hi hd U T J.finite B.middle h⟩

end Langlands.Endoscopy.ECR.SymmetricBlocks
