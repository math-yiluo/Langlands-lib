import Langlands.Global.AdelicTruncationSectorGeometry

/-! # Uniform sector comparisons from the witnesses of the truncation estimate

The truncation estimate (Delorme 2023, Theorem 7.1) for a standard parabolic family supplies,
for one Eisenstein family and one test form, a regularity threshold, weak pairing expansions on
an open dense generic set of imaginary parameters, and a function `ω` that agrees there with the
regularized pairing of the expansions and is approximated by the truncated pairings: the error
decays exponentially in the cutoff on each fixed sector, uniformly for parameters in a bounded
set (Theorem 7.1 (ii), journal p. 26). This module combines finitely many such witnesses, evaluated at parameters that depend
linearly on a common parameter, into one comparison at the central point `1`: for every sector
opening there are uniform constants for all terms, all parameters of a bounded set whose images
lie in the generic sets, and all sector cutoffs regular above a common threshold. It also shows
that the parameters whose images lie in all generic sets are dense in every open set when the
linear maps are surjective.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (𝓕 : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (𝓕.p 𝓕.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme 𝓕.i 𝓕.ν ∅)
    (Standard.leviScheme 𝓕.i 𝓕.ν ∅))

omit [NumberField F] in
/-- Regularity above a threshold implies regularity above every smaller threshold. -/
theorem IsRegularTruncationParameter.mono {R R' : ℝ} (hR : R ≤ R') {T : V 𝓕.T}
    (hT : 𝓕.IsRegularTruncationParameter R' T) : 𝓕.IsRegularTruncationParameter R T :=
  ⟨hT.1, fun α hα => hR.trans (hT.2 α hα)⟩

/-- The central weight `1 + ‖eZ (log Z)‖ ^ k` of the truncation estimate is at most `2` at the
unit central point. -/
theorem one_add_norm_characterLog_one_pow_le {nZ : ℕ}
    (eZ : RealCharacterDual F (𝓕.P 𝓕.top) ≃ₗ[ℝ] (Fin nZ → ℝ)) (k : ℕ) :
    1 + ‖eZ (characterLog F (𝓕.P 𝓕.top) (1 : 𝓕.positiveSplitComponent 𝓕.top).val)‖ ^ k ≤ 2 := by
  rw [OneMemClass.coe_one, characterLog_one, map_zero, norm_zero]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · rw [zero_pow hk.ne']
    norm_num

/-- A finite family of positive reals has a common positive lower bound. -/
private theorem exists_pos_le_of_finite {β : Type} [Finite β] (ε : β → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ i, ε₀ ≤ ε i := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min ε
    exact ⟨ε i₀, hε i₀, hi₀⟩

/-- **Uniform sector comparisons from estimate witnesses.** Let `Ix` be a finite set of terms.
For each term `i` let `yL i` be a continuous linear map from the common parameters
`x : Fin n → ℝ` to the parameters `Fin (nL i) → ℝ` of the term, `ψ i y` and `Φ i` functions on
`G(𝔸)`, `R i` a threshold, `expansion i y Z` weak pairing data, `ω i` a function of the cutoff,
the central point and the complex parameter, and `generic i` a set of parameters. Assume that
`ω i T 1` agrees with the regularized pairing of `expansion i y 1` at the imaginary parameter
`i y` for `y ∈ generic i` and `T` regular above `R i`, and that the truncated pairings of
`ψ i y` and `Φ i` are integrable and approximate `ω i` with exponential decay in the cutoff, as
in the conclusion of the truncation estimate. Let `B₀` be bounded with `yL i x ∈ generic i` for
`x ∈ B₀`, and `R₀ ≥ R i` for all `i`. Then for every sector opening `δ > 0` there are uniform
constants `B ≥ 0` and `ε > 0` such that for all `x ∈ B₀`, all terms and every sector cutoff
`τ` regular above `R₀`, the truncated pairing at the central point `1` is defined and differs
from the regularized pairing of `expansion i (yL i x) 1` by at most `B e^{-ε ‖τ‖}`. -/
def UniformComparisonsOfEstimateWitnessesStatement : Prop :=
  ∀ (vol : StandardIndex F G 𝓕.i 𝓕.ν → ℝ) {m n nZ : ℕ} (eT : V 𝓕.T ≃ₗ[ℝ] (Fin m → ℝ))
    (eZ : RealCharacterDual F (𝓕.P 𝓕.top) ≃ₗ[ℝ] (Fin nZ → ℝ)) (T₀ : V 𝓕.T) (R₀ : ℝ)
    {Ix : Type} [Fintype Ix] (nL : Ix → ℕ)
    (yL : ∀ i, (Fin n → ℝ) →L[ℝ] (Fin (nL i) → ℝ))
    (ψ : ∀ i, (Fin (nL i) → ℝ) → AdelicGroupPoints F G → ℂ)
    (Φ : Ix → AdelicGroupPoints F G → ℂ) (R : Ix → ℝ)
    (expansion : ∀ i, (Fin (nL i) → ℝ) → 𝓕.positiveSplitComponent 𝓕.top →
      ∀ Q, 𝓕.UnitaryPairingExpansion Q)
    (ω : ∀ i, V 𝓕.T → 𝓕.positiveSplitComponent 𝓕.top → (Fin (nL i) → ℂ) → ℂ)
    (generic : ∀ i, Set (Fin (nL i) → ℝ)) (B₀ : Set (Fin n → ℝ)),
    Bornology.IsBounded B₀ → (∀ i, R i ≤ R₀) → (∀ x ∈ B₀, ∀ i, yL i x ∈ generic i) →
    (∀ i T, 𝓕.IsRegularTruncationParameter (R i) T → ∀ y ∈ generic i,
      ω i T 1 (fun j => (y j : ℂ) * Complex.I) = 𝓕.regularizedPairing vol (expansion i y 1) T) →
    (∀ i, ∀ δ : ℝ, 0 < δ → ∀ Λ : Set (Fin (nL i) → ℝ), Bornology.IsBounded Λ →
      ∃ (B ε : ℝ) (k : ℕ), 0 < B ∧ 0 < ε ∧
      ∀ T, 𝓕.IsRegularTruncationParameter (R i) T →
      (∀ α ∈ simpleRelativeRoots 𝓕.i 𝓕.ν, δ * ‖eT T‖ ≤ eval 𝓕.T α T) →
      ∀ Z, ∀ y ∈ Λ,
        IntegrableOn (𝓕.truncatedPairingIntegrand Z (ψ i y) (Φ i))
          (𝓕.truncationRegion hK C T₀ T) (normOneRationalQuotientHaarMeasure F G) ∧
        ‖𝓕.truncatedPairing hK C T₀ T Z (ψ i y) (Φ i) -
            ω i T Z (fun j => (y j : ℂ) * Complex.I)‖ ≤
          B * Real.exp (-ε * ‖eT T‖) *
            (1 + ‖eZ (characterLog F (𝓕.P 𝓕.top) Z.val)‖ ^ k)) →
    ∀ δ : ℝ, 0 < δ → ∃ (B ε : ℝ), 0 ≤ B ∧ 0 < ε ∧
      ∀ x ∈ B₀, ∀ (i : Ix), ∀ τ ∈ 𝓕.truncationSector eT δ,
        𝓕.IsRegularTruncationParameter R₀ (eT.symm τ) →
        IntegrableOn (𝓕.truncatedPairingIntegrand 1 (ψ i (yL i x)) (Φ i))
            (𝓕.truncationRegion hK C T₀ (eT.symm τ)) (normOneRationalQuotientHaarMeasure F G) ∧
          ‖𝓕.truncatedPairing hK C T₀ (eT.symm τ) 1 (ψ i (yL i x)) (Φ i) -
            𝓕.regularizedPairing vol (expansion i (yL i x) 1) (eT.symm τ)‖ ≤
            B * Real.exp (-(ε * ‖τ‖))

theorem uniformComparisons_of_estimateWitnesses :
    𝓕.UniformComparisonsOfEstimateWitnessesStatement hK C := by
  intro vol m n nZ eT eZ T₀ R₀ Ix _ nL yL ψ Φ R expansion ω generic B₀ hB₀ hR hgen hω hest
    δ hδ
  have hΛ (i : Ix) : Bornology.IsBounded (yL i '' B₀) := (yL i).lipschitzWith.isBounded_image hB₀
  choose B ε k hB hε hbound using fun i => hest i δ hδ (yL i '' B₀) (hΛ i)
  obtain ⟨ε₀, hε₀, hε₀le⟩ := exists_pos_le_of_finite ε hε
  refine ⟨∑ i, 2 * B i, ε₀, Finset.sum_nonneg fun i _ => by linarith [hB i], hε₀, ?_⟩
  intro x hx i τ hτ hreg
  have hregi : 𝓕.IsRegularTruncationParameter (R i) (eT.symm τ) :=
    IsRegularTruncationParameter.mono 𝓕 (hR i) hreg
  have hsec : ∀ α ∈ simpleRelativeRoots 𝓕.i 𝓕.ν, δ * ‖eT (eT.symm τ)‖ ≤ eval 𝓕.T α (eT.symm τ) := by
    intro α hα
    rw [eT.apply_symm_apply]
    exact hτ.2 α hα
  obtain ⟨hint, hb⟩ := hbound i (eT.symm τ) hregi hsec 1 (yL i x) ⟨x, hx, rfl⟩
  refine ⟨hint, ?_⟩
  rw [hω i (eT.symm τ) hregi (yL i x) (hgen x hx i), eT.apply_symm_apply] at hb
  have hw := 𝓕.one_add_norm_characterLog_one_pow_le eZ (k i)
  have hexp : Real.exp (-ε i * ‖τ‖) ≤ Real.exp (-(ε₀ * ‖τ‖)) := by
    rw [Real.exp_le_exp, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (hε₀le i) (norm_nonneg τ))
  have hBi : 2 * B i ≤ ∑ j, 2 * B j :=
    Finset.single_le_sum (f := fun j => 2 * B j) (fun j _ => by linarith [hB j])
      (Finset.mem_univ i)
  calc _ ≤ B i * Real.exp (-ε i * ‖τ‖) *
        (1 + ‖eZ (characterLog F (𝓕.P 𝓕.top) (1 : 𝓕.positiveSplitComponent 𝓕.top).val)‖ ^ k i) :=
        hb
    _ ≤ B i * Real.exp (-(ε₀ * ‖τ‖)) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp (hB i).le) hw (by positivity)
          (mul_nonneg (hB i).le (Real.exp_nonneg _))
    _ = 2 * B i * Real.exp (-(ε₀ * ‖τ‖)) := by ring
    _ ≤ (∑ j, 2 * B j) * Real.exp (-(ε₀ * ‖τ‖)) :=
        mul_le_mul_of_nonneg_right hBi (Real.exp_nonneg _)

/-- **Density of the good parameters.** If each `yL i` is a surjective continuous linear map and
each `generic i` is open and dense, then every open set `U` of common parameters is contained in
the closure of the set of its points whose images lie in all generic sets; this set is open. -/
theorem isOpen_and_subset_closure_generic_preimages {n : ℕ} {Ix : Type} [Finite Ix]
    (nL : Ix → ℕ) (yL : ∀ i, (Fin n → ℝ) →L[ℝ] (Fin (nL i) → ℝ))
    (hsurj : ∀ i, Function.Surjective (yL i)) (generic : ∀ i, Set (Fin (nL i) → ℝ))
    (hopen : ∀ i, IsOpen (generic i)) (hdense : ∀ i, Dense (generic i))
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) :
    IsOpen (U ∩ ⋂ i, yL i ⁻¹' generic i) ∧ U ⊆ closure (U ∩ ⋂ i, yL i ⁻¹' generic i) := by
  have hpo (i : Ix) : IsOpen (yL i ⁻¹' generic i) := (hopen i).preimage (yL i).continuous
  have hpd (i : Ix) : Dense (yL i ⁻¹' generic i) :=
    (hdense i).preimage ((yL i).isOpenMap (hsurj i))
  have hio : IsOpen (⋂ i, yL i ⁻¹' generic i) := isOpen_iInter_of_finite hpo
  have hid : Dense (⋂ i, yL i ⁻¹' generic i) := dense_iInter_of_isOpen hpo hpd
  exact ⟨hU.inter hio, hid.open_subset_closure_inter hU⟩

end Langlands.Global.StandardParabolicFamily
