import Langlands.Global.AdelicCharacteristicRegularizedIncrement
import Langlands.Global.AdelicTruncationSectorGeometry
import Langlands.Global.AdelicEisensteinTemperedTruncationEstimate

/-! # Comparable increments from bounds on the proper shell differences

Delorme proves the comparable-increment estimate of Lemma 7.2 by splitting the increment of the
characteristic-to-regularized discrepancy into the contributions of the proper standard
parabolics `Q`: the integral over the shell `C^Q_{T+S,T}` minus the regularized integrals of the
weak terms of the parabolics contained in `Q` over the corresponding faces, and by bounding each
contribution by a function of type (7.21). This module states those bounds for a family of
integrands and regularized data (`HasProperShellDifferenceBounds`) and proves that they give the
comparable-increment estimate in the form used by `TruncationAnalyticAssemblyStatement`.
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
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "QG" => NormOneRationalQuotient F G
local notation "dG" => normOneRationalQuotientHaarMeasure F G

/-- **Bounds of type (7.21) for the proper shell differences.** For every `δ > 0` and every
bounded set `B₀ ⊆ U` of parameters there are `B ≥ 0` and `ε > 0` such that, for every proper
standard index `Q`, every `x ∈ B₀` and all cutoffs `T = eT⁻¹ t`, `S = eT⁻¹ s` in the sector of
margin `δ` with `T` regular above `R₀` and `‖s‖ ≤ ‖t‖`, the integral of `f x` over the presented
characteristic shell of `Q` minus the weighted regularized face integrals of the data `data x I`
for `I ≤ Q` has norm at most `B e^{-ε ‖t‖}`. -/
def HasProperShellDifferenceBounds {K : Subgroup (AdelicGroupPoints F G)}
    (hK : IsIwasawaCompact (fam.p fam.bot) K)
    (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
      (Standard.leviScheme fam.i fam.ν ∅))
    {m n : ℕ} (eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)) (T₀ : V fam.T) (R₀ : ℝ) (vol : Idx → ℝ)
    (f : (Fin n → ℝ) → QG → ℂ) (data : (Fin n → ℝ) → ∀ I : Idx, fam.UnitaryPairingExpansion I)
    (U : Set (Fin n → ℝ)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ B₀ ⊆ U, Bornology.IsBounded B₀ →
    ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧ ∀ Q : Idx, Q ≠ fam.top → ∀ x ∈ B₀,
      ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
        fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
        ‖fam.presentedCharacteristicShellIntegral hK C Q T₀ (eT.symm t) (eT.symm s) (f x) -
          ∑ᶠ I : {I : Idx // I ≤ Q}, (vol I.val : ℂ) *
            (data x I.val).relativeFaceIntegral I.property (eT.symm t) (eT.symm s)‖ ≤
          B * Real.exp (-ε * ‖t‖)

/-- **Comparable increments from the proper shell bounds** (Delorme 2023, Lemma 7.2, final
step). For Iwasawa-compact `K`, compact factors `C` with compact subgroup `K` satisfying the rational
coverings (7.1), and a base point `T₀`, there is a threshold `R > 0` such that for every
`R₀ ≥ R` the following holds. If the integrands `f x` are integrable on the characteristic
regions of the cutoffs regular above `R₀`, the data `data x` are regular for `x ∈ U`, the function
`ω` agrees at these cutoffs and on `U` with the regularized pairing of the data, and the proper
shell differences satisfy `HasProperShellDifferenceBounds`, then the characteristic-to-regularized
discrepancies at `T` and `T + S` differ by at most `B e^{-ε ‖t‖}` on every bounded subset of
`U`. -/
def ProperShellComparableIncrementsStatement : Prop :=
  ∀ {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
    (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
      (Standard.leviScheme fam.i fam.ν ∅)),
    C.compactSubgroup = K → IsRationalCovering C → ∀ T₀ : V fam.T,
    ∃ R > 0, ∀ R₀ : ℝ, R ≤ R₀ → ∀ {m n : ℕ} (eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)) (vol : Idx → ℝ)
      (f : (Fin n → ℝ) → QG → ℂ)
      (data : (Fin n → ℝ) → ∀ I : Idx, fam.UnitaryPairingExpansion I) (U : Set (Fin n → ℝ))
      (ω : V fam.T → (Fin n → ℂ) → ℂ) (ix : (Fin n → ℝ) → (Fin n → ℂ)),
      (∀ x ∈ U, ∀ I, (data x I).IsRegular) →
      (∀ T, fam.IsRegularTruncationParameter R₀ T → ∀ x,
        IntegrableOn (f x) (fam.truncationRegion hK C T₀ T) dG) →
      (∀ T, fam.IsRegularTruncationParameter R₀ T → ∀ x ∈ U,
        ω T (ix x) = fam.regularizedPairing vol (data x) T) →
      fam.HasProperShellDifferenceBounds hK C eT T₀ R₀ vol f data U →
      ∀ δ : ℝ, 0 < δ → ∀ B₀ ⊆ U, Bornology.IsBounded B₀ →
        ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧ ∀ x ∈ B₀,
          ∀ t ∈ fam.truncationSector eT δ, ∀ s ∈ fam.truncationSector eT δ,
            fam.IsRegularTruncationParameter R₀ (eT.symm t) → ‖s‖ ≤ ‖t‖ →
            dist ((∫ q in fam.truncationRegion hK C T₀ (eT.symm t), f x q ∂dG) -
                ω (eT.symm t) (ix x))
              ((∫ q in fam.truncationRegion hK C T₀ (eT.symm (t + s)), f x q ∂dG) -
                ω (eT.symm (t + s)) (ix x)) ≤ B * Real.exp (-ε * ‖t‖)

set_option maxHeartbeats 1600000 in
/-- The increment of the discrepancy is the finite sum over the proper standard parabolics of the
shell differences (`characteristicRegularizedIncrement`); each is bounded by `B e^{-ε ‖t‖}`, so
the increment is bounded by the number of proper standard parabolics times that bound. -/
theorem comparableIncrements_of_properShellBounds :
    fam.ProperShellComparableIncrementsStatement := by
  intro K hK C hC hcov T₀
  let : Finite Idx :=
    (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).finite_subsets.to_subtype
  let : Fintype Idx := Fintype.ofFinite _
  obtain ⟨R, hR, hinc⟩ := fam.characteristicRegularizedIncrement hK C hC hcov T₀
  refine ⟨R, hR, ?_⟩
  intro R₀ hRR₀ m n eT vol f data U ω ix hreg hint hω hshell δ hδ B₀ hB₀ hbd
  obtain ⟨B, ε, hB, hε, hbound⟩ := hshell δ hδ B₀ hB₀ hbd
  refine ⟨(Fintype.card {Q : Idx // Q ≠ fam.top} : ℝ) * B, ε, by positivity, hε,
    fun x hx t ht s hs hregt hst => ?_⟩
  have hxU : x ∈ U := hB₀ hx
  have hTS : eT.symm (t + s) = eT.symm t + eT.symm s := map_add _ _ _
  have hSdom : ∀ α ∈ Δ, 0 ≤ eval fam.T α (eT.symm s) := fun α hα =>
    (mul_nonneg hδ.le (norm_nonneg s)).trans (hs.2 α hα)
  have hregts : fam.IsRegularTruncationParameter R₀ (eT.symm t + eT.symm s) := by
    refine ⟨add_mem hregt.1 hs.1, fun α hα => ?_⟩
    rw [map_add]
    linarith [hregt.2 α hα, hSdom α hα]
  have hcut : ∀ α ∈ Δ, R ≤ eval fam.T α (eT.symm t) := fun α hα => hRR₀.trans (hregt.2 α hα)
  have h := hinc (eT.symm t) (eT.symm s) hcut hregt.1 hs.1 hSdom (f x)
    (hint _ hregts x) vol (data x) (hreg x hxU)
  dsimp only at h
  obtain ⟨-, heq⟩ := h
  rw [hTS, hω _ hregt x hxU, hω _ hregts x hxU, dist_comm, dist_eq_norm, heq,
    finsum_eq_sum_of_fintype]
  calc _ ≤ ∑ Q : {Q : Idx // Q ≠ fam.top}, B * Real.exp (-ε * ‖t‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Q _ => ?_)
        exact hbound Q.val Q.property x hx t ht s hs hregt hst
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end Langlands.Global.StandardParabolicFamily
