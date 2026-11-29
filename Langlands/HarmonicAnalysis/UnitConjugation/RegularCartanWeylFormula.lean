import Langlands.Analysis.Local.LieChartTransport
import Langlands.BaseChange.FiniteAlgebraAnalyticNorm
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.HarmonicAnalysis.UnitConjugation.CartanOrbitalMajorant
import Langlands.HarmonicAnalysis.UnitConjugation.CenterDecomposition
import Langlands.HarmonicAnalysis.UnitConjugation.InvariantDistribution
import Langlands.HarmonicAnalysis.UnitConjugation.PairingHaar
import Langlands.HarmonicAnalysis.UnitConjugation.PairingUnitHaar
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCentralizerStructure
import Langlands.HarmonicAnalysis.UnitConjugation.TraceFormPairing

/-! # Weyl's integration formula for one regular centralizer of a semisimple local algebra -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory Measure Module QuotientIntegration Langlands.Analysis.WeylChart
open LinearHaarScaling.Internal
open scoped ENNReal

universe u v

/-- **Weyl's integration formula for one regular centralizer.** Let `A` be a finite-dimensional
semisimple algebra over a nonarchimedean local field `F` of characteristic zero and `x` a regular
element with (commutative) centralizer `C` and conjugation centralizer `H`. For a compatible
quotient measure `ν` on `H \ Aˣ`, an additive Haar measure `μC` on `C` and an additive Haar
measure `μA` on `A` there is a constant `0 < c < ∞` such that for every measurable
`f : A → [0, ∞]`

`∫⁻ (q, y), |η(y)| f(g⁻¹ y g) d(ν × μC) = c ∫⁻_{Sat} f dμA`,

where `q = H g` and `Sat` is the set of conjugates of regular elements of `C`. -/
theorem lintegral_cartanOrbitalPoint (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (A : Type v) [Ring A] [Algebra F A]
    [FiniteDimensional F A] [IsSemisimpleRing A] [TopologicalSpace A] [IsModuleTopology F A]
    [IsTopologicalRing A] [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    {x : A} (hx : x ∈ regularSet F A)
    (hC : ∀ y z : Subalgebra.centralizer F (Set.singleton x), y * z = z * y)
    [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
    [BorelSpace (LeftQuotient (conjugationCentralizer x))]
    (μG : Measure Aˣ) [μG.IsHaarMeasure]
    (μH : Measure (conjugationCentralizer x)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (conjugationCentralizer x)))
    (hν : IsCompatible (conjugationCentralizer x) μG μH ν)
    (μC : Measure (Subalgebra.centralizer F (Set.singleton x))) [μC.IsAddHaarMeasure]
    (μA : Measure A) [μA.IsAddHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ f : A → ℝ≥0∞, Measurable f →
      ∫⁻ z, absE (adjointEta F (z.2 : A)) * f (cartanOrbitalPoint F x hC z) ∂(ν.prod μC) =
        c * ∫⁻ Y in cartanOrbitalPoint F x hC '' {z | (z.2 : A) ∈ regularSet F A}, f Y ∂μA := by
  classical
  -- invariance of the Haar measures, from the trace form
  have hμGr : μG.IsMulRightInvariant :=
    pairingUnitHaarUnimodularity F A (traceFormPairing F A) μG isInvariantPairing_traceFormPairing
  have hconjA := pairingHaarPreservation (traceFormPairing F A) μA isInvariantPairing_traceFormPairing
  -- the analytic structures
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : NormedRing A := Langlands.BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := Langlands.BaseChange.finiteAlgebraNormedAlgebra F A
  let : ProperSpace A := FiniteDimensional.proper F A
  let : @CompleteSpace A PseudoMetricSpace.toUniformSpace := complete_of_proper
  let : IsUltrametricDist A := Langlands.BaseChange.finiteAlgebraNormedRing_ultrametric F A
  -- a unit with the same centralizer
  obtain ⟨c, hc⟩ := exists_isUnit_add_algebraMap F x
  set γ : Aˣ := hc.unit
  have hγval : (γ : A) = x + algebraMap F A c := hc.unit_spec
  obtain ⟨hcompl, -, -, hred⟩ := regularCentralizerStructure F A x hx
  have hCeq : Subalgebra.centralizer F (Set.singleton x) = centralizerAlg F γ := by
    change Subalgebra.centralizer F ({x} : Set A) = Subalgebra.centralizer F {(γ : A)}
    rw [hγval, centralizer_add_algebraMap]
  have hHeq : conjugationCentralizer x = torusGroup γ :=
    conjugationCentralizer_eq_centralizer F x c γ hγval
  set a : A := algebraMap F A c
  have hxa : x = (γ : A) - a := by rw [hγval]; abel
  have hrange : LinearMap.range (defect F γ) = LinearMap.range (adjointEndomorphism F x) := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨w * ((γ⁻¹ : Aˣ) : A), ?_⟩
      have e1 : w * ((γ⁻¹ : Aˣ) : A) * (γ : A) = w := by rw [mul_assoc, Units.inv_mul, mul_one]
      have hca : a * (w * ((γ⁻¹ : Aˣ) : A)) = w * ((γ⁻¹ : Aˣ) : A) * a := Algebra.commutes c _
      rw [adjointEndomorphism_apply, defect_apply, hxa]
      calc ((γ : A) - a) * (w * ((γ⁻¹ : Aˣ) : A)) - w * ((γ⁻¹ : Aˣ) : A) * ((γ : A) - a)
          = (γ : A) * w * ((γ⁻¹ : Aˣ) : A) - w * ((γ⁻¹ : Aˣ) : A) * (γ : A) -
              (a * (w * ((γ⁻¹ : Aˣ) : A)) - w * ((γ⁻¹ : Aˣ) : A) * a) := by noncomm_ring
        _ = (γ : A) * w * ((γ⁻¹ : Aˣ) : A) - w := by rw [e1, hca, sub_self, sub_zero]
    · rintro ⟨w, rfl⟩
      refine ⟨w * (γ : A), ?_⟩
      have e2 : (γ : A) * (w * (γ : A)) * ((γ⁻¹ : Aˣ) : A) = (γ : A) * w := by
        rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
      have hca : a * w = w * a := Algebra.commutes c w
      rw [adjointEndomorphism_apply, defect_apply, e2, hxa]
      calc (γ : A) * w - w * (γ : A) = (γ : A) * w - w * (γ : A) - (a * w - w * a) := by
            rw [hca, sub_self, sub_zero]
        _ = ((γ : A) - a) * w - w * ((γ : A) - a) := by noncomm_ring
  have hγ : IsRegularPosition F γ := by
    unfold IsRegularPosition
    rw [hrange, ← hCeq]
    exact hcompl
  have hdim : finrank F (centralizerAlg F γ) = lieAlgebraRank F A := by
    rw [← hCeq]
    exact finrank_centralizer_eq_lieAlgebraRank F hx hcompl.symm
  have hcommγ : ∀ a b : centralizerAlg F γ, a * b = b * a := fun a b => by
    apply Subtype.ext
    have h := congrArg Subtype.val (hC ⟨a, hCeq.ge a.property⟩ ⟨b, hCeq.ge b.property⟩)
    exact h
  have : IsReduced (centralizerAlg F γ) :=
    isReduced_of_injective (Subalgebra.inclusion hCeq.ge).toRingHom
      (Subalgebra.inclusion_injective hCeq.ge)
  have hfin := finiteIndex_torusGroup_cartanNormalizer hcommγ
  have hHC : ∀ h : conjugationCentralizer x, ((h : Aˣ) : A) ∈
      Subalgebra.centralizer F (Set.singleton x) := by
    intro h
    rw [Subalgebra.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff.1 hz]
    exact ((mem_conjugationCentralizer_iff x h.val).1 h.property).symm
  have hconj : ∀ g : Aˣ, μA.map (unitConj g) = μA := by
    intro g
    have h := (hconjA g⁻¹).map_eq
    convert h using 2
    funext z
    simp [conjugationHomeomorph, unitConj_apply]
  obtain ⟨K, hK0, hKtop, hformula⟩ := lintegral_conjOrbitMap_of_eq hγ hHeq hCeq hHC hC μG μH ν
    hν μC μA hconj hfin
  -- the weight is the absolute value of `η`
  have habsE0 : absE (0 : F) = 0 := by rw [absE, map_zero, ENNReal.coe_zero]
  have hm : ∀ L : LinearMap.range (defect F γ) ≃ₗ[F] LinearMap.range (defect F γ),
      (addHaar : Measure (LinearMap.range (defect F γ))).map L =
        (absE (LinearMap.det (L : LinearMap.range (defect F γ) →ₗ[F]
          LinearMap.range (defect F γ))))⁻¹ • addHaar := by
    intro L
    have := isModuleTopology_submodule (F := F) (LinearMap.range (defect F γ))
    have hne : distribHaarChar F (LinearEquiv.det L) ≠ 0 :=
      (distribHaarChar_pos (A := F) (g := LinearEquiv.det L)).ne'
    rw [map_linearEquiv_addHaar addHaar L, ENNReal.smul_def, ENNReal.coe_inv hne, ← absE_units,
      LinearEquiv.coe_det]
  have hweight (z : LeftQuotient (conjugationCentralizer x) ×
      Subalgebra.centralizer F (Set.singleton x)) :
      transverseWeight F γ ⟨(z.2 : A), hCeq.le z.2.property⟩ = absE (adjointEta F (z.2 : A)) := by
    rw [transverseWeight_eq_of_scaling absE habsE0 hm,
      det_transverseAd_eq_adjointEta hγ hcommγ hdim]
  have hmap : conjOrbitMap hHC hC = cartanOrbitalPoint F x hC := by
    funext z
    obtain ⟨q, y⟩ := z
    induction q using Quotient.inductionOn with
    | h g => rfl
  have hset : {p : LeftQuotient (conjugationCentralizer x) ×
      Subalgebra.centralizer F (Set.singleton x) |
        IsTransverselyRegular (F := F) (hCeq.le p.2.property)} =
      {z | (z.2 : A) ∈ regularSet F A} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    rw [isTransverselyRegular_iff_det_ne_zero, det_transverseAd_eq_adjointEta hγ hcommγ hdim]
    rfl
  refine ⟨(((torusGroup γ).subgroupOf (cartanNormalizer F γ)).index : ℝ≥0∞) * K,
    mul_ne_zero (Nat.cast_ne_zero.2 hfin.index_ne_zero) hK0,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hKtop, fun f hf => ?_⟩
  have h := hformula f hf
  simp only [hweight, hmap, hset] at h
  exact h

end Langlands.HarmonicAnalysis.UnitConjugation
