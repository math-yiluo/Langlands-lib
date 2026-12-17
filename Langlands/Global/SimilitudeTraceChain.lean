import Langlands.Global.HermitianSplitOrder
import Langlands.Global.SimilitudeCovolumeScaling
import Langlands.Global.SimilitudeSliceConjugation

/-! # Composition of trace covolume comparisons through a hermitian twist -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution
open scoped NNReal ENNReal
namespace Langlands.Global
open WeilSiegel
attribute [local instance] finiteAdelicBorel
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    {σ τ ω : AlgebraInvolution ℚ B} {Λ : Subring B}
private local instance (ρ : AlgebraInvolution ℚ B) : BorelSpace ρ.FiniteAdelicPoints := ⟨rfl⟩

/-- The two involutions have equal quotient mass for every trace-compatible
choice of measures. -/
def TraceCovolumeComparison (σ τ : AlgebraInvolution ℚ B) : Prop :=
  ∀ {m : Measure σ.SlicePoints} {m' : Measure τ.SlicePoints}
    {ν : Measure (LeftQuotient σ.rationalSliceSubgroup)}
    {ν' : Measure (LeftQuotient τ.rationalSliceSubgroup)},
    AreTraceCompatible σ τ m m' → IsCompatible σ.rationalSliceSubgroup m Measure.count ν →
    IsCompatible τ.rationalSliceSubgroup m' Measure.count ν' → ν Set.univ = ν' Set.univ

variable {f : Measure σ.FiniteAdelicPoints} {g : Measure τ.FiniteAdelicPoints}
    {k : Measure ω.FiniteAdelicPoints}

omit [Module.Finite ℚ B] in
/-- Cancel a common finite measure by using a basis at the common level. -/
theorem AreFiniteCongruenceTraceCompatible.cancel_left
    (hΛ : σ.IsStableOrder Λ) (h : AreFiniteCongruenceTraceCompatible σ τ f g Λ)
    (h' : AreFiniteCongruenceTraceCompatible σ ω f k Λ) :
    AreFiniteCongruenceTraceCompatible τ ω g k Λ := by
  obtain ⟨a,ha,h₁⟩ := h
  obtain ⟨b,hb,h₂⟩ := h'
  refine ⟨a*b,mul_pos ha hb,?_⟩
  intro N hn hd c d
  let : Module.IsTorsionFree ℤ B := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ B
  let : Module.Finite ℤ (σ.congruenceLieLattice Λ N) :=
    Module.Finite.of_fg (congruenceLieLattice_fg σ _ hΛ.fg hΛ.span hn)
  let e := Module.finBasis ℤ (σ.congruenceLieLattice Λ N)
  exact (h₁ N hn ((dvd_mul_right a b).trans hd) e c).symm.trans
    (h₂ N hn ((dvd_mul_left b a).trans hd) e d)

variable [IsSimpleRing B]

private theorem traceProduct_compatible [f.IsHaarMeasure] [g.IsHaarMeasure]
    (hΛ : σ.IsStableOrder Λ) (h : AreFiniteCongruenceTraceCompatible σ τ f g Λ) :
    AreTraceCompatible σ τ (σ.sliceProductMeasure σ.realSliceTraceHaar f)
      (τ.sliceProductMeasure τ.realSliceTraceHaar g) :=
  ⟨_,_,_,_,1,σ.isSliceProductHaar_prod _ _ σ.realSliceTraceHaar_spec.1 inferInstance,
    τ.isSliceProductHaar_prod _ _ τ.realSliceTraceHaar_spec.1 inferInstance,
    σ.realSliceTraceHaar_spec.2,τ.realSliceTraceHaar_spec.2,Λ,hΛ,h⟩

/-- The common reference product can be scaled to match a prescribed finite
Haar on the original group. -/
theorem exists_finiteTraceCompatible_twist (hσ : σ.IsSecondKind) (hΛ : σ.IsStableOrder Λ)
    (u : Bˣ) (hu : σ (u:B) = u) (f : Measure σ.FiniteAdelicPoints) [f.IsHaarMeasure] :
    ∃ g : Measure (σ.hermitianTwist u hu).FiniteAdelicPoints, g.IsHaarMeasure ∧
      AreFiniteCongruenceTraceCompatible σ (σ.hermitianTwist u hu) f g Λ := by
  let ρ := σ.hermitianTwist u hu
  obtain ⟨_,_,_,_,_,_,_,p,_,q,_,hp,hq,_,_,Γ,hΓ,hf⟩ :=
    σ.exists_traceCompatible_localTraceProducts hσ u hu Λ hΛ
  let := hp.finite_haar
  let := hq.finite_haar
  have hc : AreFiniteCongruenceTraceCompatible σ ρ p q Λ :=
    AreFiniteCongruenceTraceCompatible.change_order hf hΓ.fg hΓ.span hΛ.fg hΛ.span
  let : T2Space (FiniteAdeles ℚ) := t2Space_finiteAdeles ℚ
  let : LocallyCompactSpace (FiniteAdeles ℚ) := finiteAdeles_locallyCompactSpace ℚ
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : LocallyCompactSpace σ.FiniteAdelicPoints := σ.points_locallyCompactSpace (FiniteAdeles ℚ)
  let : SecondCountableTopology σ.FiniteAdelicPoints :=
    KottwitzLocal.points_secondCountableTopology σ (FiniteAdeles ℚ)
  let a := haarScalarFactor f p
  have ha : 0 < a := haarScalarFactor_pos_of_isHaarMeasure _ _
  have he : f = a • p := isMulLeftInvariant_eq_smul _ _
  obtain ⟨d,hd,hd'⟩ := hc
  refine ⟨a • q,IsHaarMeasure.nnreal_smul q ha.ne',d,hd,?_⟩
  intro N hn hN b b'
  rw [he, finiteCongruenceTraceVolume_smul, finiteCongruenceTraceVolume_smul, hd' N hn hN b b']

omit [Module.Finite ℚ B] [IsSimpleRing B] in
theorem exists_stableOrder_twist (hΛ : σ.IsStableOrder Λ) (u : Bˣ) (hu : σ (u:B) = u) :
    ∃ Γ : Subring B, (σ.hermitianTwist u hu).IsStableOrder Γ := by
  obtain ⟨d,hd,hi⟩ := exists_nsmul_mem_order hΛ.span (↑u⁻¹ : B)
  let h := even_weightedFrameLattice (a := u) (IsFrameAdjoint.twist σ u hu) hu
    (fun {_} => hΛ.stable _) hi
  refine ⟨_,stable_frameSplitOrder hΛ u h (by positivity) ?_⟩
  rw [mul_smul]
  exact Λ.toAddSubgroup.nsmul_mem hi 2

/-- A comparison through a symmetric twist composes with any subsequent
comparison, without assuming finiteness of the intermediate quotient. -/
theorem TraceCovolumeComparison.trans_twist (hσ : σ.IsSecondKind) (u : Bˣ) (hu : σ (u:B) = u)
    (h : TraceCovolumeComparison σ (σ.hermitianTwist u hu))
    (h' : TraceCovolumeComparison (σ.hermitianTwist u hu) ω) : TraceCovolumeComparison σ ω := by
  intro m m' ν ν' hm hν hν'
  suffices H : HasEqualTraceCovolumes σ ω from H.covolume_eq hm hν hν'
  obtain ⟨_,p,_,r,_,hp,hr,_,_,Δ,hΔ,he⟩ := hm
  let := hp.finite_haar
  let := hr.finite_haar
  let ρ := σ.hermitianTwist u hu
  have hpr : AreFiniteCongruenceTraceCompatible σ ω p r Δ := he
  obtain ⟨q,hq,hpq⟩ := exists_finiteTraceCompatible_twist hσ hΔ u hu p
  obtain ⟨Γ,hΓ⟩ := exists_stableOrder_twist hΔ u hu
  have hqr := (hpq.cancel_left hΔ hpr).change_order hΔ.fg hΔ.span hΓ.fg hΓ.span
  obtain ⟨ξ,hξ⟩ := σ.exists_sliceTraceQuotient hΔ.fg hΔ.span p
  obtain ⟨η,hη⟩ := ρ.exists_sliceTraceQuotient hΔ.fg hΔ.span q
  obtain ⟨ζ,hζ⟩ := ω.exists_sliceTraceQuotient hΔ.fg hΔ.span r
  exact ⟨_,_,ξ,ζ,traceProduct_compatible hΔ hpr,hξ,hζ,
    (h (traceProduct_compatible hΔ hpq) hξ hη).trans (h' (traceProduct_compatible hΓ hqr) hη hζ)⟩

/-- Rationally isomorphic involutions have equal trace covolumes. -/
theorem TraceCovolumeComparison.of_algEquiv (e : B ≃ₐ[ℚ] B)
    (he : ∀ x, e (σ x) = τ (e x)) : TraceCovolumeComparison σ τ :=
  fun hm hν hν' => similitudeCovolume_eq_of_rational_algEquiv σ τ e he hm hν hν'

end Langlands.Global
