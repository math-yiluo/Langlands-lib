import Langlands.Representation.RealReductive.UnitarySingleFactorDensity
import Langlands.Representation.RealReductive.UnitaryCartan.StableClassExistenceProof
import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof
import Langlands.Shimura.PEL.HarrisShelstadRankOneOrbitalLimit

/-!
# Normalized rank-one integrals in a singleton unitary product

The factor equivalence transports the centralizer, the Weil formula and the
trace densities to the rank-one matrix model.
-/

open Langlands.LinearLieGroup Langlands.QuotientIntegration Langlands.Shimura
  Langlands.Shimura.KottwitzReal MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Unique ι] [Fintype ι] [DecidableEq ι] {p : ι → ℕ}

local notation "A" => ProductMatrices ι 2
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "G" => productUnitaryGroup ι 2 p
local notation "U" => signatureUnitary 2 (p default)
local notation "eval" => AlgEquiv.funUnique ℝ ι Mat

omit [Fintype ι] in
private theorem map_singleFactor_centralizerLie (D : A) :
    (centralizerLie ι 2 p D).map (eval).toLinearMap =
      skewCommutant (signatureAdjoint 2 (p default)) (D default) := by
  have hD : centralizerLie ι 2 p D =
      skewCommutant (productUnitaryInvolution ι 2 p) D := by
    ext X
    rw [mem_centralizerLie_iff_mem_unitaryLie, mem_unitaryLie_iff]
    rfl
  rw [hD]
  let e := unitarySingleSkewCommutantEquiv p D
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact (e ⟨Y, hY⟩).property
  · intro hX
    let Y := e.symm ⟨X, hX⟩
    exact ⟨Y, Y.property, congrArg Subtype.val (e.apply_symm_apply ⟨X, hX⟩)⟩

/-- Evaluation identifies the point centralizer with the rank-one
stabilizer when the two matrices have the same commutant. -/
def unitarySingleRankOneCentralizerEquiv (δ : G) (v : ℝ × ℂ)
    (hδ : ∀ X : Mat, Commute X (unitaryMatrices ι 2 p δ default) ↔
      Commute X (rankOneSignatureMatrix (p default) v)) :
    pointCentralizer ι 2 p δ ≃ₜ* rankOneCentralizer (p default) v :=
  subgroupContinuousMulEquiv (unitarySingleFactorEquiv p) _ _ (by
    intro g
    rw [mem_rankOneCentralizer_iff, ← (rankOneSignatureMatrix_injective _).eq_iff,
      rankOneSignatureMatrix_adjointEquiv, mem_pointCentralizer_iff_commute]
    let a : Matˣ := (unitarySingleFactorEquiv p g).val
    let X := rankOneSignatureMatrix (p default) v
    change (a : Mat) * X * (a⁻¹ : Matˣ).val = X ↔
      Commute (unitaryMatrices ι 2 p g) (unitaryMatrices ι 2 p δ)
    have hmat : (a : Mat) = unitaryMatrices ι 2 p g default := rfl
    rw [← Units.commute_iff_mul_inv_cancel, ← hδ, hmat]
    change Commute ((eval) (unitaryMatrices ι 2 p g)) ((eval) (unitaryMatrices ι 2 p δ)) ↔ _
    simp only [Commute, SemiconjBy, ← map_mul, (eval).injective.eq_iff])

/-- A singleton trace density gives the rank-one exponential density
on the full matrix group, with the original scale. -/
theorem HasTraceDensity.hasExponentialDensity_unitarySingleFactor
    [MeasurableSpace U] [BorelSpace U] {μ : Measure G} {c : ℝ}
    (hμ : HasTraceDensity ι 2 μ (unitaryMatrices ι 2 p) (unitaryLie ι 2 p) c) :
    (rankOneUnitaryExp (p default)).HasExponentialDensity
      (μ.map (unitarySingleFactorEquiv p))
      (rankOneRealTraceForm.restrict (rankOneUnitaryLie (p default))) c := by
  apply hμ.hasExponentialDensity_of_singleFactor (unitarySingleFactorEquiv p).toHomeomorph
    (rankOneUnitaryExp (p default)) _ (unitarySingleFactorEquiv_matrix p)
  have hLie : unitaryLie ι 2 p = centralizerLie ι 2 p 1 := by
    ext X
    rw [mem_centralizerLie_iff_mem_unitaryLie]
    exact ⟨fun h => ⟨h, Commute.one_right _⟩, And.left⟩
  rw [hLie, map_singleFactor_centralizerLie]
  rfl

section Weil

variable {r : ℕ} {v : ℝ × ℂ}

local notation "J" => signatureUnitary 2 r
local notation "K" => rankOneCentralizer r v
local notation "Q" => LeftQuotient K

omit [Unique ι] [Fintype ι] [DecidableEq ι] in
private theorem integral_rankOneAdjointEquiv_eq_of_compatible
    [MeasurableSpace J] [BorelSpace J] [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace Q] [BorelSpace Q] (μJ : Measure J)
    (μK : Measure K) [μK.IsMulRightInvariant] (ν : Measure Q)
    (hν : IsCompatible K μJ μK ν) (hc : IsClosed (rankOneOrbit r v))
    {f : ℝ × ℂ → ℂ} (hf : Continuous f)
    (hK : HasCompactSupport (fun g : J => f (rankOneAdjointEquiv g⁻¹ v))) :
    (∫ g : J, f (rankOneAdjointEquiv g⁻¹ v) ∂μJ) =
      (μK.real univ) • (∫ q, f (rankOneOrbitMap hc q) ∂ν) := by
  let F (g : J) := f (rankOneAdjointEquiv g⁻¹ v)
  let ψ (q : Q) := f (rankOneOrbitMap hc q)
  have hFq (g : J) : F g = ψ (leftQuotientMap K g) := rfl
  have hψ : Continuous ψ := hf.comp (isClosedEmbedding_rankOneOrbitMap hc).continuous
  have hF : Continuous F :=
    (hψ.comp (leftQuotient_isOpenQuotientMap K).continuous).congr fun g => (hFq g).symm
  have havg (q : Q) : quotientAverage K μK F q = (μK.real univ) • ψ q := by
    induction q using Quotient.inductionOn with
    | h g =>
      rw [quotientAverage_mk]
      calc
        (∫ k : K, F (k.val * g) ∂μK) = ∫ _ : K, ψ (leftQuotientMap K g) ∂μK := by
          exact integral_congr_ae (Filter.Eventually.of_forall fun k =>
            (hFq _).trans (congrArg ψ (leftQuotientMap_subgroup_mul K k g)))
        _ = _ := integral_const _
  calc
    (∫ g, F g ∂μJ) = ∫ q, quotientAverage K μK F q ∂ν :=
      (hν.integral_formula F hF hK).symm
    _ = (μK.real univ) • (∫ q, ψ q ∂ν) :=
      (integral_congr_ae (Filter.Eventually.of_forall havg)).trans (integral_smul _ _)

end Weil

/-- With trace scales one, the rank-one adjoint integral over the full
group is the normalized fiber integral times the centralizer's mass. -/
theorem integral_rankOneAdjointEquiv_eq_normalized_of_singleFactor
    [MeasurableSpace U] [BorelSpace U]
    (μ : Measure G) [IsHaarMeasure μ]
    (hμ : HasTraceDensity ι 2 μ (unitaryMatrices ι 2 p) (unitaryLie ι 2 p) 1)
    {δ : G} (N : OrbitMeasures ι 2 p μ δ 1)
    {x ρ : ℝ} (hρ : 0 < ρ)
    (hs : rankOneQuadraticForm (rankOneSignatureSign (p default)) (x, (ρ : ℂ)) ≠ 0)
    (hδ : ∀ X : Mat, Commute X (unitaryMatrices ι 2 p δ default) ↔
      Commute X (rankOneSignatureMatrix (p default) (x, (ρ : ℂ))))
    (hc : IsClosed (rankOneOrbit (p default) (x, (ρ : ℂ))))
    {f : ℝ × ℂ → ℂ} (hf : Continuous f)
    (hK : HasCompactSupport (fun g : U => f (rankOneAdjointEquiv g⁻¹ (x, (ρ : ℂ))))) :
    (∫ g : U, f (rankOneAdjointEquiv g⁻¹ (x, (ρ : ℂ)))
        ∂(μ.map (unitarySingleFactorEquiv p))) =
      (N.centralizer.real univ) • rankOneNormalizedOrbitIntegral (p default) (x, (ρ : ℂ)) f := by
  let v : ℝ × ℂ := (x, (ρ : ℂ))
  let H := pointCentralizer ι 2 p δ
  let K := rankOneCentralizer (p default) v
  let M := rankOneMatrixCentralizer (p default) v
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace (LeftQuotient K) := borel _
  let : BorelSpace (LeftQuotient K) := ⟨rfl⟩
  let e := unitarySingleFactorEquiv (n := 2) p
  let eH := unitarySingleRankOneCentralizerEquiv δ v hδ
  have heH (g : H) : (eH g : U) = e g := rfl
  let eQ : LeftQuotient H ≃ₜ LeftQuotient K := Homeomorph.Quotient.congr e.toHomeomorph (by
    intro g k
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change k * g⁻¹ ∈ H ↔ e k * (e g)⁻¹ ∈ K
    rw [← map_inv, ← map_mul]
    exact ⟨fun h => (eH ⟨_, h⟩).property, fun h => by
      have h' := (eH.symm ⟨e (k * g⁻¹), h⟩).property
      have he : (eH.symm ⟨e (k * g⁻¹), h⟩ : G) = k * g⁻¹ :=
        e.injective (congrArg Subtype.val (eH.apply_symm_apply _))
      exact he ▸ h'⟩)
  have heQ (g : G) : eQ (leftQuotientMap H g) = leftQuotientMap K (e g) := rfl
  let : N.centralizer.IsHaarMeasure := N.haar
  let : N.centralizer.IsMulRightInvariant := N.rightInvariant
  let μU := μ.map e
  let μK := N.centralizer.map eH
  let ν := N.quotient.map eQ
  let : μU.IsHaarMeasure := e.isHaarMeasure_map μ
  let : μK.IsHaarMeasure := eH.isHaarMeasure_map N.centralizer
  let : μK.IsMulRightInvariant := isMulRightInvariant_map eH N.centralizer
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  let : TopologicalSpace.PseudoMetrizableSpace G := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace H := TopologicalSpace.PseudoMetrizableSpace.subtype _
  let : SigmaCompactSpace H := sigmaCompactSpace_of_locallyCompact_secondCountable
  let : N.centralizer.Regular := Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let : μK.Regular := Regular.map eH.toHomeomorph
  have hν : IsCompatible K μU μK ν :=
    isCompatible_map_equiv e H K eH heH eQ heQ μ N.centralizer N.quotient N.compatible
  let eM := rankOneCentralizerMatrixEquiv (p default) v
  have hcomp (g : H) : (eM (eH g)).val.val = unitaryMatrices ι 2 p g default := rfl
  have hLie :
      (centralizerLie ι 2 p (unitaryMatrices ι 2 p δ)).map (eval).toLinearMap =
        rankOneCentralizerLie (p default) x ρ := by
    rw [map_singleFactor_centralizerLie]
    ext X
    change (signatureAdjoint 2 (p default) X = -X ∧
      Commute X (unitaryMatrices ι 2 p δ default)) ↔
      (signatureAdjoint 2 (p default) X = -X ∧ Commute X (rankOneSignatureMatrix (p default) v))
    rw [hδ]
  have hKdens : (rankOneCentralizerExp (p default) x ρ).HasExponentialDensity (μK.map eM)
      (rankOneRealTraceForm.restrict (rankOneCentralizerLie (p default) x ρ)) 1 := by
    rw [show μK.map eM = N.centralizer.map (eH.trans eM) from
      Measure.map_map eM.continuous.measurable eH.continuous.measurable]
    exact N.density.hasExponentialDensity_of_singleFactor (eH.trans eM).toHomeomorph
      (rankOneCentralizerExp (p default) x ρ) hLie hcomp
  have hνnorm := harrisShelstadRankOneQuotientNormalization μU μK ν hc hρ hs
    hμ.hasExponentialDensity_unitarySingleFactor hKdens hν
  have hmass : μK.real univ = N.centralizer.real univ := by
    have he : Measurable (eH : H → K) := eH.continuous.measurable
    simp only [μK, measureReal_def]
    rw [Measure.map_apply he MeasurableSet.univ, preimage_univ]
  have hI := integral_rankOneAdjointEquiv_eq_of_compatible μU μK ν hν hc hf hK
  rw [hmass, integral_rankOneOrbitMap_eq_normalized hc ν hνnorm hf] at hI
  exact hI

end

end Langlands.RealReductive
