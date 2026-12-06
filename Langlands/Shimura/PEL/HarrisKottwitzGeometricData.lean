import Langlands.Shimura.PEL.HarrisKottwitzProductHaar
import Langlands.TraceFormula.CompactCentralizerMeasures

/-! # Rational orbit representatives and measures for the Harris geometric side -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField _root_.Algebra MeasureTheory Set
open Langlands.Global Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel Langlands.Shimura.KottwitzReal

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private theorem isTwistedConjugate_rationalPoint_iff {A : Type} [Ring A] [Algebra ℚ A]
    (σ : AlgebraInvolution ℚ A) {a b : σ.similitudes} :
    IsTwistedConjugate (rationalSubgroup σ) (MonoidHom.id (QuotientPoints σ))
      (rationalPoint σ a) (rationalPoint σ b) ↔ IsConj a b := by
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, h⟩
    refine isConj_iff.mpr ⟨g⁻¹, rationalPoint_injective σ ?_⟩
    simpa only [map_mul, map_inv, inv_inv, MonoidHom.id_apply] using h
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    refine ⟨rationalPoint σ g⁻¹, ⟨g⁻¹, rfl⟩, ?_⟩
    simpa only [map_mul, map_inv, inv_inv, MonoidHom.id_apply] using congrArg (rationalPoint σ) hg

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

local notation "σ" => D.rationalInvolution
local notation "G₁" => normOne σ
local notation "Gf" => (σ).FiniteAdelicPoints

omit [IsCMField F] [IsScalarTower E F A] [Module.Finite ℚ A] in
/-- The restriction of the real packet average to the norm-one group has compact support. -/
theorem hasCompactSupport_packetAverage {χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ} {m : ℕ}
    (f : Fin m → TestFunction σ χ) :
    HasCompactSupport (fun g : G₁ => packetAverage D f g) := by
  let f₁ (i : Fin m) (g : G₁) := (f i).toFun g
  have hf : HasCompactSupport (∑ i, f₁ i) :=
    HasCompactSupport.finset_sum (fun i _ => (f i).compact)
  have hAvg : (fun g : G₁ => packetAverage D f g) =
      (fun _ : G₁ => (m : ℂ)⁻¹) * (∑ i, f₁ i) := by
    funext g
    simp only [packetAverage, Pi.mul_apply, Finset.sum_apply, f₁]
  rw [hAvg]
  exact hf.mul_left

omit [IsCMField F] [IsScalarTower E F A] [Module.Finite ℚ A] in
/-- The packet average transforms by the common character of positive central scalars. -/
theorem packetAverage_scalar {χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ} {m : ℕ}
    (f : Fin m → TestFunction σ χ) (r : positiveRealScalars) (g : (σ).Points ℝ) :
    packetAverage D f (scalarPoint σ r.1 * g) =
      (χ (scalarCentral σ r.1) : ℂ) * packetAverage D f g := by
  unfold packetAverage
  simp_rw [TestFunction.equivariant, ← Finset.mul_sum]
  ac_rfl

/-- In the division-algebra case a real packet average and a compactly supported finite test
admit geometric-side representatives with rational centralizer covolume one. -/
def packetGeometricSide (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (μH : Measure (QuotientPoints σ)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    {χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ} {m : ℕ} (f : Fin m → TestFunction σ χ)
    (φ : Gf → ℂ) (hφ : HasCompactSupport φ) :
    {S : GeometricSide σ μH (packetAverage D f) φ //
      ∀ i, S.rationalQuotientMeasure i Set.univ = 1} :=
  Classical.indefiniteDescription _ (by
    let : LocallyCompactSpace (QuotientPoints σ) := quotientPoints_locallyCompactSpace D C
    let : PolishSpace (QuotientPoints σ) := quotientPoints_polishSpace D C
    let Γ := rationalSubgroup σ
    let : DiscreteTopology Γ :=
      SetLike.isDiscrete_iff_discreteTopology.mp (isDiscrete_rationalSubgroup D C)
    let : CompactSpace (LeftQuotient Γ) := compactSpace_rationalQuotient D C hdiv
    let ψ : QuotientPoints σ → ℂ := fun z => packetAverage D f z.1.val * φ z.2
    have hψ : HasCompactSupport ψ := by
      apply HasCompactSupport.of_support_subset_isCompact
        ((hasCompactSupport_packetAverage D f).prod hφ)
      intro z hz
      change packetAverage D f z.1.val * φ z.2 ≠ 0 at hz
      exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),
        subset_tsupport _ (right_ne_zero_of_mul hz)⟩
    obtain ⟨k, r, hDistinct, _, hCover⟩ := exists_finite_rationalOrbitRepresentatives Γ ψ hψ
    let rep : Fin k → (σ).similitudes := fun i => (r i).property.choose
    have hRep (i : Fin k) : rationalPoint σ (rep i) = (r i : QuotientPoints σ) :=
      (r i).property.choose_spec
    have hMeasures (i : Fin k) :
        ∃ d' : TwistedGeometricMeasures Γ (MonoidHom.id (QuotientPoints σ))
          (rationalPoint σ (rep i)) μH, d'.rational Set.univ = 1 := by
      rw [hRep i]
      exact exists_unitCovolume_geometricMeasures μH Γ _
        (compactSpace_rationalCentralizer_of_compact Γ (r i))
    choose measure hMass using hMeasures
    refine ⟨{
      count := k
      rep := rep
      distinct := ?_
      covers := ?_
      centralizerMeasure := fun i => (measure i).centralizer
      rightInvariant := fun i => (measure i).rightInvariant
      finiteOnCompacts := fun i => (measure i).finiteOnCompacts
      openPos := fun i => (measure i).openPos
      quotientMeasure := fun i => (measure i).orbital
      rationalQuotientMeasure := fun i => (measure i).rational
      compatible := fun i => (measure i).orbital_compatible
      rationalCompatible := fun i => (measure i).rational_compatible
    }, hMass⟩
    · intro i j hij
      apply hDistinct
      rw [← hRep i, ← hRep j]
      exact (isTwistedConjugate_rationalPoint_iff σ).mpr hij
    · rintro γ ⟨z, hz⟩
      let γ' : Γ := ⟨rationalPoint σ γ, ⟨γ, rfl⟩⟩
      have hTest (w : QuotientPoints σ) :
          orbitTest σ (packetAverage D f) φ γ w =
            (χ (scalarCentral σ (scale σ ((σ).diagonalPoints ℝ γ))) : ℂ) * ψ w := by
        let a : positiveRealScalars :=
          ⟨scale σ ((σ).diagonalPoints ℝ γ), scale_mem_positiveRealScalars σ _⟩
        change packetAverage D f (scalarPoint σ a.1 * w.1.val) * φ w.2 = _
        rw [packetAverage_scalar D f a, mul_assoc]
      obtain ⟨i, hi⟩ := hCover γ' ⟨z, fun hzero => hz (by rw [hTest, hzero, mul_zero])⟩
      refine ⟨i, (isTwistedConjugate_rationalPoint_iff σ).mp ?_⟩
      rw [hRep i]
      exact hi)

end Langlands.Shimura.KottwitzGlobal
