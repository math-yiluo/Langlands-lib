import Langlands.Global.AdelicProperShellComparableIncrements
import Langlands.Global.AdelicCharacteristicShellRemainder

/-! # Proper shell differences from weak remainder bounds

For an integrand of the form `q ↦ u q · conj v q` on the norm-one rational quotient, Delorme
bounds the difference between the integral over the shell of a proper standard parabolic `Q`
and the integral of the product of the weak constant terms along `Q` by (7.17), (7.18) and the
tempered estimates (his (7.22)). Together with a bound for the weak shell integral minus the
matching regularized face integrals, this bounds the shell difference of
`HasProperShellDifferenceBounds`. This module states the weak remainder data for one shell
(`HasWeakShellRemainderData`) and proves that they give `HasProperShellDifferenceBounds`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace ArthurTruncation AdelicGroupPoints AdelicSiegelFactors

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "QG" => NormOneRationalQuotient F G
local notation "ΓG" => rationalNormOneSubgroup F G
local notation "Y[" Q "]" => LeftCosetSpace (parabolicRationalNormOneSubgroup (F := F) (fam.p Q))
local notation "ΓP[" Q "]" => parabolicRationalNormOneSubgroup (F := F) (fam.p Q)
local notation "dP[" Q "]" =>
  LeftCosetSpace.haarQuotientMeasure (parabolicRationalNormOneSubgroup (fam.p Q))
    (isDiscrete_parabolicRationalNormOneSubgroup (fam.p Q))

/-- **Weak remainder data for one proper shell** (Delorme (7.17), (7.18) and (7.22)), for the
sector of margin `δ` and the parameters in `B₀`. There are functions `u₀ x` and `v₀` on the
rational quotient of `P_Q` (in Delorme's argument the weak constant terms along `Q`) and
constants `M, ε > 0`, `p`, `B ≥ 0`, `ε' > 0` such that, for every `x ∈ B₀` and all cutoffs
`T = eT⁻¹ t`, `S = eT⁻¹ s` in the sector with `T` regular above `R₀` and `‖s‖ ≤ ‖t‖`:

* at every point `g` of the shell of `Q`, with `w = |δ_{P_0}^{1/2}(g)|`, the values `u x [g]` and
  `v [g]` are bounded by `w M (1 + ‖t‖)^p`, and their differences with `u₀ x [g]_Q` and
  `v₀ [g]_Q` are bounded by `w M e^{-ε ‖t‖}`;
* the integral of `u₀ x · conj v₀` over the shell, minus the weighted relative face integrals of
  the data `data x I` for `I ≤ Q`, has norm at most `B e^{-ε' ‖t‖}`. -/
def HasWeakShellRemainderData {K : Subgroup (AdelicGroupPoints F G)}
    (hK : IsIwasawaCompact (fam.p fam.bot) K)
    (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
      (Standard.leviScheme fam.i fam.ν ∅))
    {m n : ℕ} (eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)) (Q : Idx) (T₀ : V fam.T) (R₀ : ℝ)
    (vol : Idx → ℝ) (u : (Fin n → ℝ) → QG → ℂ) (v : QG → ℂ)
    (data : (Fin n → ℝ) → ∀ I : Idx, fam.UnitaryPairingExpansion I) (δ : ℝ)
    (B₀ : Set (Fin n → ℝ)) : Prop :=
  ∃ (u₀ : (Fin n → ℝ) → Y[Q] → ℂ) (v₀ : Y[Q] → ℂ) (M ε B ε' : ℝ) (p : ℕ),
    (∀ x, Measurable (u₀ x)) ∧ Measurable v₀ ∧ 0 < M ∧ 0 < ε ∧ 0 ≤ B ∧ 0 < ε' ∧
    ∀ x ∈ B₀, ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
      fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
      (∀ g ∈ fam.characteristicShellPoints Q hK C T₀ (eT.symm t) (eT.symm s),
        ‖u x (LeftCosetSpace.mk ΓG g)‖ ≤
            ‖fam.minimalShellHalfModulus hK g.val‖ * (M * (1 + ‖t‖) ^ p) ∧
          ‖v (LeftCosetSpace.mk ΓG g)‖ ≤
            ‖fam.minimalShellHalfModulus hK g.val‖ * (M * (1 + ‖t‖) ^ p) ∧
          ‖u x (LeftCosetSpace.mk ΓG g) - u₀ x (LeftCosetSpace.mk ΓP[Q] g)‖ ≤
            ‖fam.minimalShellHalfModulus hK g.val‖ * (M * Real.exp (-(ε * ‖t‖))) ∧
          ‖v (LeftCosetSpace.mk ΓG g) - v₀ (LeftCosetSpace.mk ΓP[Q] g)‖ ≤
            ‖fam.minimalShellHalfModulus hK g.val‖ * (M * Real.exp (-(ε * ‖t‖)))) ∧
      ‖(∫ q in fam.presentedCharacteristicShellLift Q hK C T₀ (eT.symm t) (eT.symm s),
          u₀ x q * star (v₀ q) ∂dP[Q]) -
        ∑ᶠ I : {I : Idx // I ≤ Q}, (vol I.val : ℂ) *
          (data x I.val).relativeFaceIntegral I.property (eT.symm t) (eT.symm s)‖ ≤
        B * Real.exp (-ε' * ‖t‖)

/-- **Proper shell differences from weak remainder bounds** (Delorme 2023, (7.22) in the proof
of Lemma 7.2). If `u x` and `v` are measurable on the norm-one rational quotient and, for every
margin `δ > 0`, every bounded `B₀ ⊆ U` and every proper standard index `Q`, the weak remainder
data `HasWeakShellRemainderData` exist, then the integrands `q ↦ u x q · conj v q` and the data
satisfy `HasProperShellDifferenceBounds`. -/
def ProperShellRemainderBoundsStatement : Prop :=
  ∀ {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
    (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
      (Standard.leviScheme fam.i fam.ν ∅)),
    IsRationalCovering C →
    ∀ (T₀ : V fam.T) {m n : ℕ} (eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)) (R₀ : ℝ) (vol : Idx → ℝ)
      (u : (Fin n → ℝ) → QG → ℂ) (v : QG → ℂ)
      (data : (Fin n → ℝ) → ∀ I : Idx, fam.UnitaryPairingExpansion I) (U : Set (Fin n → ℝ)),
      (∀ x, Measurable (u x)) → Measurable v →
      (∀ δ : ℝ, 0 < δ → ∀ B₀ ⊆ U, Bornology.IsBounded B₀ → ∀ Q : Idx, Q ≠ fam.top →
        fam.HasWeakShellRemainderData hK C eT Q T₀ R₀ vol u v data δ B₀) →
      fam.HasProperShellDifferenceBounds hK C eT T₀ R₀ vol (fun x q => u x q * star (v q))
        data U

set_option maxHeartbeats 1600000 in
/-- Apply `characteristicShellRemainder` on each proper shell with `k₀ = 1`, add the weak shell
bound, and take the sum of the constants and the least exponent over the finitely many proper
standard indices. -/
theorem properShellRemainderBounds : fam.ProperShellRemainderBoundsStatement := by
  intro K hK C hcov T₀ m n eT R₀ vol u v data U hu hv hdata δ hδ B₀ hB₀ hbd
  let : Finite Idx :=
    (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).finite_subsets.to_subtype
  let : Fintype {Q : Idx // Q ≠ fam.top} := Fintype.ofFinite _
  have hShell (Q : {Q : Idx // Q ≠ fam.top}) : ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧
      ∀ x ∈ B₀, ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
        fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
        ‖fam.presentedCharacteristicShellIntegral hK C Q.val T₀ (eT.symm t) (eT.symm s)
            (fun q => u x q * star (v q)) -
          ∑ᶠ I : {I : Idx // I ≤ Q.val}, (vol I.val : ℂ) *
            (data x I.val).relativeFaceIntegral I.property (eT.symm t) (eT.symm s)‖ ≤
          B * Real.exp (-ε * ‖t‖) := by
    obtain ⟨u₀, v₀, M, ε, B, ε', p, hu₀, hv₀, hM, hε, hB, hε', hbound⟩ :=
      hdata δ hδ B₀ hB₀ hbd Q.val Q.property
    let π := LeftCosetSpace.projectionOfLE (fam.parabolicRationalNormOneSubgroup_le Q.val)
    let f (x : Fin n → ℝ) : Y[Q.val] → ℂ := u x ∘ π
    let g (_ : Fin n → ℝ) : Y[Q.val] → ℂ := v ∘ π
    have hmeas (x : Fin n → ℝ) : Measurable (f x) ∧ Measurable (g x) ∧ Measurable (u₀ x) ∧
        Measurable ((fun _ : Fin n → ℝ => v₀) x) :=
      ⟨(hu x).comp (LeftCosetSpace.measurable_projectionOfLE _),
        hv.comp (LeftCosetSpace.measurable_projectionOfLE _), hu₀ x, hv₀⟩
    obtain ⟨B₁, hB₁, decay, hdecay, hrem⟩ := fam.characteristicShellRemainder Q.val hK C eT hcov
      T₀ 1 zero_le_one (Fin n → ℝ) f g u₀ (fun _ => v₀) hmeas M ε hM hε p
    refine ⟨B₁ + B, min decay ε', by positivity, lt_min hdecay hε',
      fun x hx t ht s hs hreg hst => ?_⟩
    obtain ⟨hpt, hweak⟩ := hbound x hx t ht s hs hreg hst
    have ht' : eT (eT.symm t) = t := eT.apply_symm_apply t
    have hs' : eT (eT.symm s) = s := eT.apply_symm_apply s
    have h := hrem x (eT.symm t) (eT.symm s) (by rw [ht', hs', one_mul]; exact hst)
      (fun y hy => by
        rw [ht']
        exact hpt y hy)
    dsimp only at h
    rw [ht'] at h
    obtain ⟨-, -, hdiff⟩ := h
    have hexp₁ : Real.exp (-(decay * ‖t‖)) ≤ Real.exp (-min decay ε' * ‖t‖) :=
      Real.exp_le_exp.mpr (by
        rw [neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
    have hexp₂ : Real.exp (-ε' * ‖t‖) ≤ Real.exp (-min decay ε' * ‖t‖) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
        (norm_nonneg _))
    calc _ ≤ ‖fam.presentedCharacteristicShellIntegral hK C Q.val T₀ (eT.symm t) (eT.symm s)
              (fun q => u x q * star (v q)) -
            ∫ q in fam.presentedCharacteristicShellLift Q.val hK C T₀ (eT.symm t) (eT.symm s),
              u₀ x q * star (v₀ q) ∂dP[Q.val]‖ +
          ‖(∫ q in fam.presentedCharacteristicShellLift Q.val hK C T₀ (eT.symm t) (eT.symm s),
              u₀ x q * star (v₀ q) ∂dP[Q.val]) -
            ∑ᶠ I : {I : Idx // I ≤ Q.val}, (vol I.val : ℂ) *
              (data x I.val).relativeFaceIntegral I.property (eT.symm t) (eT.symm s)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ B₁ * Real.exp (-(decay * ‖t‖)) + B * Real.exp (-ε' * ‖t‖) := add_le_add hdiff hweak
      _ ≤ B₁ * Real.exp (-min decay ε' * ‖t‖) + B * Real.exp (-min decay ε' * ‖t‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hexp₁ hB₁.le) (mul_le_mul_of_nonneg_left hexp₂ hB)
      _ = _ := (add_mul _ _ _).symm
  choose B eps hB₀' heps hBnd using hShell
  let s₀ : Finset ℝ := insert 1 (Finset.univ.image eps)
  have hs₀ : s₀.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let ε := s₀.min' hs₀
  have hε : 0 < ε := by
    change 0 < s₀.min' hs₀
    rcases Finset.mem_insert.mp (Finset.min'_mem s₀ hs₀) with h | h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨Q, _, hq⟩ := Finset.mem_image.mp h
      rw [← hq]
      exact heps Q
  have hεle (Q : {Q : Idx // Q ≠ fam.top}) : ε ≤ eps Q :=
    Finset.min'_le s₀ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ Q)))
  refine ⟨∑ Q : {Q : Idx // Q ≠ fam.top}, B Q, ε, Finset.sum_nonneg fun _ _ => hB₀' _, hε,
    fun Q hQ x hx t ht s hs hreg hst => ?_⟩
  refine (hBnd ⟨Q, hQ⟩ x hx t ht s hs hreg hst).trans ?_
  have hexp : Real.exp (-eps ⟨Q, hQ⟩ * ‖t‖) ≤ Real.exp (-ε * ‖t‖) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hεle _)) (norm_nonneg _))
  calc B ⟨Q, hQ⟩ * Real.exp (-eps ⟨Q, hQ⟩ * ‖t‖) ≤ B ⟨Q, hQ⟩ * Real.exp (-ε * ‖t‖) :=
        mul_le_mul_of_nonneg_left hexp (hB₀' _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun Q _ => hB₀' Q)
          (Finset.mem_univ (⟨Q, hQ⟩ : {Q : Idx // Q ≠ fam.top}))) (Real.exp_nonneg _)

end Langlands.Global.StandardParabolicFamily
