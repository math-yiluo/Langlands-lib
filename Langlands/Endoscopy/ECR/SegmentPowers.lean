import Langlands.Endoscopy.ECR.TwistedPowers
import Langlands.Endoscopy.ECR.SegmentSecond

/-! # Highest twisted derivatives of a single segment quotient -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear MeasureTheory BaseChange HarmonicAnalysis TwistedExtension Packet
open scoped Classical DirectSum
universe u v w r

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {n d : ℕ} {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (hs : IsSupercuspidal τ) (hi : τ.IsIrreducible)
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    (hd : 0 < d)
    [∀ n, MeasurableSpace (GeneralLinear n E.Carrier)]
    [∀ n, BorelSpace (GeneralLinear n E.Carrier)]
    (μ : ∀ n, Measure (GeneralLinear n E.Carrier)) [∀ n, (μ n).IsHaarMeasure]
    {A : SmoothRep.{0,v,max v w} ℂ (GeneralLinear n E.Carrier)}
    (J : SegmentModel.{v,w} ({} : E.TopologicalData) A)
    (T : TwistedExtension (glTwist σ n hσ) A.representation)

/-- The twisted trace of a segment quotient in the direct sum across ranks. -/
def SegmentModel.character : ⨁ i, Characters.{u,v,max v w} σ hσ μ i :=
  inclusion σ hσ μ n (finiteCharacter σ hσ (μ n) T J.finite)

include hc in
theorem SegmentModel.character_ne_zero : J.character σ hσ μ T ≠ 0 := by
  intro h
  have hz := inclusion_injective σ hσ μ n (h.trans (map_zero _).symm)
  exact T.trace_ne_zero (continuous_glTwist σ n hσ hc) (glTwist_glTwist σ n hσ)
    ((finiteLengthAdmissibility E {}).1 _ A J.finite) J.simple (μ n) (congrArg Subtype.val hz)

variable [∀ m, MeasurableSpace (Product d m E.Carrier)]
    [∀ m, BorelSpace (Product d m E.Carrier)]

local notation "hit" => Endpoints (E := E) σ τ J.seg

theorem SegmentModel.total_ne_zero_iff :
    (totalDerivative σ hσ hc τ hs.1 hi hd μ) (J.character σ hσ μ T) ≠ 0 ↔ 2*d ≤ n ∧ hit := by
  by_cases h : n < 2*d
  · rw [SegmentModel.character,totalDerivative_low σ hσ hc τ hs.1 hi hd μ h]
    simp [not_le.mpr h]
  obtain ⟨m,hm⟩ : ∃ m, n = d+m+d := ⟨n-2*d,by omega⟩
  subst n
  rw [SegmentModel.character,totalDerivative_inclusion, and_iff_right (by omega : 2*d ≤ d+m+d)]
  let x := step σ hσ hc τ hs.1 hi hd μ m (finiteCharacter σ hσ (μ (d+m+d)) T J.finite)
  have he : inclusion σ hσ μ m x = 0 ↔ x.val = 0 := by
    constructor
    · intro hz
      exact congrArg Subtype.val (inclusion_injective σ hσ μ m (hz.trans (map_zero _).symm))
    · intro hz
      rw [show x = 0 from Subtype.ext hz,map_zero]
  change inclusion σ hσ μ m x ≠ 0 ↔ _
  rw [ne_eq,he]
  unfold x
  rw [step_character σ hσ hc τ hs.1 hi hd μ T J.finite Measure.haar]
  exact J.twisted_ne_zero_iff σ hσ hc τ hs hi hd T Measure.haar (μ m)

theorem SegmentModel.total_twice : (totalDerivative σ hσ hc τ hs.1 hi hd μ) ((totalDerivative σ hσ hc τ hs.1 hi hd μ) (J.character σ hσ μ T)) = 0 := by
  by_cases h : n < 2*d*2
  · have hz := GradedDerivative.divided_above (V := Characters.{u,v,max v w} σ hσ μ)
      (d := d) (step σ hσ hc τ hs.1 hi hd μ) 2 h (finiteCharacter σ hσ (μ n) T J.finite)
    rw [divided,LinearMap.smul_apply,smul_eq_zero] at hz
    exact hz.resolve_left (by norm_num [Nat.factorial])
  obtain ⟨m,hm⟩ : ∃ m, n = d+(d+m+d)+d := ⟨n-2*d*2,by omega⟩
  subst n
  rw [SegmentModel.character,totalDerivative_inclusion,totalDerivative_inclusion]
  refine (congrArg (inclusion σ hσ μ m) (show _ = 0 from Subtype.ext ?_)).trans (map_zero _)
  exact J.twisted_twice σ hσ hc τ hs hi hd Measure.haar Measure.haar
    (μ (d+(d+m+d)+d)) (μ (d+m+d)) (μ m) T ((finiteLengthAdmissibility E {}).1 _ A J.finite)

/-- Exact support in the derivative order, including the small-rank boundary. -/
theorem SegmentModel.divided_ne_zero_iff (k : ℕ) :
    divided (totalDerivative σ hσ hc τ hs.1 hi hd μ) k (J.character σ hσ μ T) ≠ 0 ↔ k = 0 ∨ (k = 1 ∧ 2*d ≤ n ∧ hit) := by
  match k with
  | 0 => simp [J.character_ne_zero σ hσ hc μ T]
  | 1 => simp [J.total_ne_zero_iff σ hσ hc τ hs hi hd μ T]
  | k+2 =>
    rw [divided,LinearMap.smul_apply,pow_add,Module.End.mul_apply,pow_two,
      Module.End.mul_apply,J.total_twice σ hσ hc τ hs hi hd μ T,map_zero,smul_zero]
    simp

end Langlands.Endoscopy.ECR.SymmetricBlocks
