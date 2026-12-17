import Langlands.Endoscopy.Weighted.TorusPositiveCharacters
import Langlands.Representation.Plancherel.TorusNormKernelCompactnessProof
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation
import Langlands.GroupScheme.Rational.ScalarExtensionTopology
import Langlands.Shimura.ProPLevels

/-! # Principal units in geometric torus coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology IsLocalRing
open scoped CategoryTheory.MonObj ValuativeRel NNReal
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois Langlands.LocalGalois.Separable
open Langlands.AlgebraicGeometry.PointTopology Langlands.Plancherel.TorusNormKernel

namespace Langlands.Endoscopy.Weighted

universe u

private theorem principal_of_power {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField v.valuationSubring) p]
    (x : K) (n : ℕ) (hx : v (x ^ (p ^ n) - 1) < 1) : v (x - 1) < 1 := by
  have hl : v x ≤ 1 := by
    have h := v.map_add_le hx.le (map_one v).le
    rw [sub_add_cancel, map_pow] at h
    exact le_of_not_gt fun hg => (one_lt_pow₀ hg (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).not_ge h
  let a : v.valuationSubring := ⟨x, hl⟩
  have he (b : v.valuationSubring) : residue _ b = 0 ↔ v (b : K) < 1 :=
    (residue_eq_zero_iff _).trans (Valuation.mem_maximalIdeal_iff K v)
  have h := (he (a ^ (p ^ n) - 1)).mpr hx
  apply (he (a - 1)).mp
  apply eq_zero_of_pow_eq_zero (n := p ^ n)
  rw [map_sub, map_one, sub_pow_char_pow, one_pow]
  rwa [map_sub, map_pow, map_one] at h

private theorem small_prime {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (p : ℕ) [CharP (ResidueField v.valuationSubring) p] : v (p : K) < 1 := by
  have he : residue v.valuationSubring (p : v.valuationSubring) = 0 := by
    rw [map_natCast, CharP.cast_eq_zero _ p]
  have h := (Valuation.mem_maximalIdeal_iff K v).mp ((residue_eq_zero_iff _).mp he)
  simpa using h

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

local notation "Ω" => SeparableClosure F

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem tendsto_of_characters {E : Type u} [Field E] [Algebra F E]
    [TopologicalSpace E] [IsTopologicalRing E] (hi : IsInducing (algebraMap F E))
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [IsAffine (baseChanged F E G).X.left] (hs : IsSplitTorus (baseChanged F E G))
    (s : ℕ → rationalPoints G)
    (h : ∀ χ : rationalCharacters (baseChanged F E G),
      Tendsto (fun n => rationalCharacterEval χ (rationalExtend F E G (s n))) atTop (𝓝 1)) :
    letI := rationalPointTopology F G.X
    Tendsto s atTop (𝓝 1) := by
  let _ := rationalPointTopology F G.X
  obtain ⟨I, _, ⟨e⟩⟩ := hs
  let _ := Fintype.ofFinite I
  apply (isEmbedding_rationalPointEvaluation F G.X).isInducing.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro a
  change Tendsto (fun n => rationalPointAlgebraHom F G.X (s n) a) atTop
    (𝓝 (rationalPointAlgebraHom F G.X (1 : rationalPoints G) a))
  apply hi.tendsto_nhds_iff.mpr
  obtain ⟨Φ, hΦ, he⟩ := exists_continuous_of_splitCharacters e
    ((Limits.pullback.fst G.X.hom (GaloisPointComparison.baseMap F E)).appTop.hom a)
  have hv (x : rationalPoints G) : algebraMap F E (rationalPointAlgebraHom F G.X x a) =
      Φ (fun i => rationalCharacterEval (splitCharacter e i) (rationalExtend F E G x)) := by
    rw [← he, rationalPointAlgebraHom_rationalExtend]
  simp only [Function.comp_def, hv, map_one]
  exact (hΦ.tendsto _).comp (tendsto_pi_nhds.mpr fun i => h (splitCharacter e i))

local instance : NontriviallyNormedField F := localNormedField F
local instance : IsUltrametricDist F := localNormedField_ultrametric F
local instance : CompleteSpace F := localNormedField_complete F
local instance : NontriviallyNormedField Ω := sepClosureNormedField F
local instance : NormedAlgebra F Ω := spectralNorm.normedAlgebra F Ω
local instance : IsUltrametricDist Ω :=
  IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.mpr
    (isNonarchimedean_spectralNorm (K := F))

private theorem tendsto_principal (x : Ωˣ) :
    Tendsto (fun n : ℕ => x ^ (ringChar 𝓀[F] ^ n)) atTop (𝓝 1) ↔
      sepClosureValuation F ((x : Ω) - 1) < 1 := by
  let p₀ := ringChar 𝓀[F]
  let v := sepClosureValuation F
  have : Fact p₀.Prime := ⟨CharP.prime_ringChar 𝓀[F]⟩
  have : CharP (ResidueField v.valuationSubring) p₀ :=
    charP_of_injective_ringHom (residueToSepClosure F).injective p₀
  have hv (z : Ω) : v z < 1 ↔ ‖z‖ < 1 := NNReal.coe_lt_coe.symm
  rw [Units.isEmbedding_val₀.isInducing.tendsto_nhds_iff]
  simp only [Function.comp_def, Units.val_pow_eq_pow_val, Units.val_one]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp h 1 zero_lt_one).exists
    rw [dist_eq_norm] at hn
    exact principal_of_power v (p := p₀) (x : Ω) n ((hv _).mpr hn)
  · intro h
    have hp : ‖(p₀ : Ω)‖ < 1 := (hv _).mp (small_prime v p₀)
    exact Shimura.PrincipalUnits.tendsto_pow_pow (norm_one.le) hp ((hv _).mp h)

/-- Detection of the intrinsic positive subgroup by characterwise reduction. -/
theorem torusPositiveCharacters {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp) : TorusPositiveCharactersStatement T hT := by
  let _ := rationalPointTopology F T.X
  let _ := rationalPointTopology (SeparableClosure F) (baseChanged F (SeparableClosure F) T.toGrp).X
  have : IsAffine (baseChanged F (SeparableClosure F) T.toGrp).X.left := by
    change IsAffine (Limits.pullback T.X.hom (GaloisPointComparison.baseMap F (SeparableClosure F)))
    infer_instance
  have hi := algebraMap_isometry F (SeparableClosure F)
  have hs : IsSplitTorus (baseChanged F (SeparableClosure F) T.toGrp) :=
    toriAreSplit_of_isSepClosed _ _ (IsTorus.baseChange_of_isAlgebraic F _ _ hT)
  intro t
  constructor
  · intro ht χ
    apply (tendsto_principal _).mp
    have hc := (continuous_rationalCharacterEval _ χ).comp
      (continuous_rationalExtend F (SeparableClosure F) T.toGrp hi.continuous)
    have h : Tendsto (fun n : ℕ => t ^ (ringChar 𝓀[F] ^ n)) atTop (𝓝 1) := ht
    simpa only [Function.comp_def, map_one, map_pow] using (hc.tendsto _).comp h
  · intro h
    apply tendsto_of_characters hi.isEmbedding.isInducing T.toGrp hs
      (fun n : ℕ => t ^ (ringChar 𝓀[F] ^ n))
    intro χ
    simpa only [map_pow] using (tendsto_principal _).mpr (h χ)

end Langlands.Endoscopy.Weighted
