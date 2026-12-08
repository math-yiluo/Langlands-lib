import Langlands.Analysis.FiniteDimensionalInterpolation
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockAnalyticJet
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactWeightedTranslation
import Langlands.Representation.NormalizedIntertwining.Archimedean.FiniteCompactAverage
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformFlat
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesKPicture

/-! # Finite interpolation of weighted compact averages -/

noncomputable section

open MeasureTheory Set
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.CompactRepresentativeWeights
open BlockUniformGrowth FiniteVectors

variable {F : Type} [RCLike F] {n : ℕ}

local notation "GL" => Langlands.GeneralLinear n F
local notation "KU" => Matrix.unitaryGroup (Fin n) F
local notation "J" => matrixModel F n

/-- The unitary matrices form a compact space in the matrix topology. -/
theorem compactSpace_unitaryMatrices : CompactSpace KU := by
  let : CompactSpace (unitaryCompact F n) := compactSpace_unitaryCompact n
  have hc : Continuous (compactToUnitary : unitaryCompact F n → KU) :=
    (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  have hsurj : Function.Surjective (compactToUnitary : unitaryCompact F n → KU) :=
    fun k => ⟨⟨Unitary.toUnits k, k.2⟩, Subtype.ext rfl⟩
  exact ⟨by rw [← range_eq_univ.mpr hsurj]; exact isCompact_range hc⟩

variable [MeasurableSpace (Matrix.unitaryGroup (Fin n) F)]
  [BorelSpace (Matrix.unitaryGroup (Fin n) F)]
  (ν : Measure (Matrix.unitaryGroup (Fin n) F)) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant]

set_option maxHeartbeats 800000 in
/-- A finite-translation weight gives finitely many evaluations in a faithful smooth
realization that determine the weighted average of every translated block vector in
any smooth realization of the same right derivatives and compact action. -/
theorem Block.exists_finiteCompactInterpolation (π : Block F n)
    (hπ : π.IsIrreducibleAdmissible) (c : C(KU, ℂ)) (hc : IsFiniteVector leftRegular c)
    (E₀ : π.KFinite →ₗ[ℂ] (GL → ℂ)) (h₀ : Function.Injective E₀)
    (h₀s : ∀ v, ContMDiff J 𝓘(ℝ, ℂ) ∞ (E₀ v))
    (h₀D : ∀ X v, E₀ (blockDerivative π X v) = rightDerivative J X (E₀ v))
    (h₀K : ∀ k v m, E₀ (π.gkRep k v) m = E₀ v (m * Unitary.toUnits k)) :
    ∃ (r : ℕ) (pts : Fin r → GL) (b : Fin r → π.KFinite),
      ∀ (E : π.KFinite →ₗ[ℂ] (GL → ℂ)),
        (∀ v, ContMDiff J 𝓘(ℝ, ℂ) ∞ (E v)) →
        (∀ X v, E (blockDerivative π X v) = rightDerivative J X (E v)) →
        (∀ k v m, E (π.gkRep k v) m = E v (m * Unitary.toUnits k)) →
        ∀ v m, compactWeightedTranslate ν c (fun q => m * Unitary.toUnits q) (E v) =
          ∑ i, E (b i) m • compactWeightedTranslate ν c (fun q => pts i * Unitary.toUnits q)
            (E₀ v) := by
  let : CompactSpace KU := compactSpace_unitaryMatrices
  let D := blockDerivative π
  have hfin : ∀ v, IsFiniteVector π.gkRep v := fun v => kFiniteRep_isFiniteVector _ _ v
  have hcont : ∀ (v : π.KFinite) (ℓ : Module.Dual ℂ π.KFinite),
      Continuous fun k => ℓ (π.gkRep k v) := kFiniteRep_continuous π.space π.smooth _
  let A := algebraicCompactAverage π.gkRep hfin hcont ν c
  obtain ⟨U, hU, hAU⟩ := exists_finiteDimensional_algebraicCompactAverage
    π.gkRep hfin hcont ν hπ.2 c hc
  let : FiniteDimensional ℂ U := hU
  let P := U.map E₀
  let : FiniteDimensional ℂ P := inferInstanceAs (FiniteDimensional ℂ (U.map E₀))
  obtain ⟨r, pts, ℓ, hℓ, hinterp⟩ := Langlands.Analysis.exists_interpolation P
  have hpre (i : Fin r) : ∃ v ∈ U, E₀ v = ℓ i := Submodule.mem_map.mp (hℓ i)
  choose b _ hb using hpre
  have hsum (u : π.KFinite) (hu : u ∈ U) :
      u = ∑ i, E₀ u (pts i) • b i := by
    apply h₀
    funext a
    have h := hinterp (E₀ u) (Submodule.mem_map_of_mem hu) a
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb] using h
  refine ⟨r, pts, b, fun E hEs hED hEK v m => ?_⟩
  have hshift (p : GL) : Continuous (fun q : KU => p * Unitary.toUnits q) :=
    continuous_const.mul continuous_unitary_toUnits
  let W (p : GL) (H : π.KFinite →ₗ[ℂ] (GL → ℂ))
      (hH : ∀ u, ContMDiff J 𝓘(ℝ, ℂ) ∞ (H u)) :=
    compactWeightedRealization ν c (hshift p) H fun u => (hH u).continuous
  have hWs (p : GL) (H : π.KFinite →ₗ[ℂ] (GL → ℂ))
      (hH : ∀ u, ContMDiff J 𝓘(ℝ, ℂ) ∞ (H u)) (u : π.KFinite) :
      ContMDiff J 𝓘(ℝ, ℂ) ∞ (W p H hH u) :=
    (compactWeightedTranslate_smooth ν c (hshift p) (hH u)).1
  have hWD (p : GL) (H : π.KFinite →ₗ[ℂ] (GL → ℂ))
      (hH : ∀ u, ContMDiff J 𝓘(ℝ, ℂ) ∞ (H u))
      (hHD : ∀ X u, H (D X u) = rightDerivative J X (H u)) (X) (u : π.KFinite) :
      W p H hH (D X u) = rightDerivative J X (W p H hH u) := by
    change compactWeightedTranslate ν c _ (H (D X u)) = _
    rw [hHD]
    exact ((compactWeightedTranslate_smooth ν c (hshift p) (hH u)).2 X).symm
  have hWK (p : GL) (H : π.KFinite →ₗ[ℂ] (GL → ℂ))
      (hH : ∀ u, ContMDiff J 𝓘(ℝ, ℂ) ∞ (H u))
      (hHK : ∀ k u a, H (π.gkRep k u) a = H u (a * Unitary.toUnits k))
      (k : KU) (u : π.KFinite) :
      W p H hH u (Unitary.toUnits k) = H (A (π.gkRep k u)) p := by
    let L : Module.Dual ℂ π.KFinite := (LinearMap.proj p).comp H
    change _ = L (A (π.gkRep k u))
    rw [show L (A (π.gkRep k u)) = _ from
      dual_algebraicCompactAverage π.gkRep hfin hcont ν c (π.gkRep k u) L]
    apply integral_congr_ae
    filter_upwards [] with q
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, L, hHK, mul_assoc]
  let H₁ := W m E hEs
  let H₂ : π.KFinite →ₗ[ℂ] (GL → ℂ) :=
    ∑ i, E (b i) m • W (pts i) E₀ h₀s
  have hterms (u : π.KFinite) (i : Fin r) :
      ContMDiff J 𝓘(ℝ, ℂ) ∞ (E (b i) m • W (pts i) E₀ h₀s u) :=
    smooth_const_mul _ (hWs _ _ h₀s u)
  have h₂s (u : π.KFinite) : ContMDiff J 𝓘(ℝ, ℂ) ∞ (H₂ u) := by
    simp only [H₂, LinearMap.sum_apply, LinearMap.smul_apply]
    have h := contMDiff_finsetSum (t := Finset.univ) fun i _ => hterms u i
    convert h using 1
    funext a
    exact Finset.sum_apply _ _ _
  have h₂D (X : Matrix (Fin n) (Fin n) F) (u : π.KFinite) :
      H₂ (D X u) = rightDerivative J X (H₂ u) := by
    simp only [H₂, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [rightDerivative_finsetSum Finset.univ _ (hterms u)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rightDerivative_smul (hWs (pts i) E₀ h₀s u), hWD (pts i) E₀ h₀s h₀D X u]
  have hcompact (u : π.KFinite) (k : GL) (hk : k ∈ unitaryCompact F n) :
      H₁ u k = H₂ u k := by
    let k₀ := compactToUnitary (⟨k, hk⟩ : unitaryCompact F n)
    have hk₀ : Unitary.toUnits k₀ = k := toUnits_compactToUnitary ⟨k, hk⟩
    rw [← hk₀]
    calc
      H₁ u (Unitary.toUnits k₀) = E (A (π.gkRep k₀ u)) m := hWK m E hEs hEK k₀ u
      _ = ∑ i, E (b i) m * E₀ (A (π.gkRep k₀ u)) (pts i) := by
        have h := congrArg (fun z : π.KFinite => E z m)
          (hsum _ (hAU (π.gkRep k₀ u)))
        simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
          using h
      _ = H₂ u (Unitary.toUnits k₀) := by
        simp only [H₂, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, hWK _ E₀ h₀s h₀K]
  have hEq : H₁ = H₂ := eq_of_unitaryEval_of_blockLaplacian D
    (hWs m E hEs) h₂s (hWD m E hEs hED) h₂D (exists_monic_blockLaplacian π hπ) hcompact
  change W m E hEs v = ∑ i, E (b i) m • W (pts i) E₀ h₀s v
  simpa only [H₁, H₂, LinearMap.sum_apply, LinearMap.smul_apply] using
    LinearMap.congr_fun hEq v

end Langlands.NormalizedIntertwining.Archimedean
