import Langlands.Representation.NormalizedIntertwining.RefinementStageDescent
import Langlands.Representation.NormalizedIntertwining.ScaledAffineValueComparison
import Langlands.Representation.NormalizedIntertwining.NormalizedComposition
import Langlands.Representation.NormalizedIntertwining.NormalizedValueUniqueness

/-!
# Scaled values under refinement of the inducing blocks

The intertwining square for normalized operators on a convergence chamber
extends to the regular values of scaled presentations at corresponding
parameters. The vertical maps come from fixed embeddings of the coarse
blocks into the corresponding inner inductions.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis _root_.Polynomial

universe uF uV

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {B : BlockShape N} (S : BlockRefinement B) {σ : Equiv.Perm (Fin B.length)}
  {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
  {ξ : Blocks.{uF, max uF uV} F.canonicalTopologicalData (B.flatten S)}

local notation "T" => F.canonicalTopologicalData
local notation "τ" => refinedPermutation B S σ

set_option maxHeartbeats 1500000 in
private theorem scaling_relation_of_cross_eq
    (R R' V : RationalFamily ξ (permutedBlocks τ ξ) id (permutedParameter τ))
    (c : (Fin (B.flatten S).length → ℂ) → ℂ) (hc : IsEntire c)
    (hcross : ∀ w, R'.denAt w • R.num w = R.denAt w • R'.num w)
    (hV : ∀ w, R.denAt w • V.num w = (V.denAt w * c w) • R.num w) :
    ∀ w, R'.denAt w • V.num w = (V.denAt w * c w) • R'.num w := by
  refine V.smul_num_eq_of_isOpen R' R'.denAt (fun w => V.denAt w * c w)
    (isEntire_regularEval T R'.den) ((isEntire_regularEval T V.den).mul hc)
    (isEntire_regularEval T R.den).isOpen_ne_zero R.den_ne_zero ?_
  intro w hw
  apply smul_right_injective _ hw
  change R.denAt w • (R'.denAt w • V.num w) = R.denAt w • ((V.denAt w * c w) • R'.num w)
  rw [smul_comm (R.denAt w) (R'.denAt w), hV w,
    smul_comm (R'.denAt w) (V.denAt w * c w), hcross w,
    smul_comm (V.denAt w * c w) (R.denAt w)]

set_option maxHeartbeats 1500000 in
/-- The scaled value square at an affine refinement parameter, using the
embeddings induced by the fixed block maps. -/
def RefinementScaledValueStatement : Prop :=
  ∀ (v : Fin (B.flatten S).length → ℂ)
    (f : FixedRefinementStageMaps T (B.flatten S) B S (B.flattenBlockEquiv S)
      (flatten_size_symm S) (J := π) (ξ := ξ) (v := v)),
    (∀ i, Function.Injective (f i)) →
    let u := affineExponents (flattenOuter S) v
    (∀ b : ℝ, ∃ d : ℝ, ∀ t ∈ convergenceChamber σ d, u t ∈ convergenceChamber τ b) →
    (∀ L e Lf ef, IsInversionPairFactors F ψ ν σ π L e →
      IsInversionPairFactors F ψ ν τ ξ Lf ef →
      ∃ d : ℝ, ∀ t ∈ convergenceChamber σ d, normalizingNumerator T σ L t ≠ 0 ∧
        normalizingNumerator T τ Lf (u t) = normalizingNumerator T σ L t ∧
        normalizingDenominator T τ Lf ef (u t) = normalizingDenominator T σ L e t) →
    ∀ (P Q : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
      (R V : RationalFamily ξ (permutedBlocks τ ξ) id (permutedParameter τ))
      (c : (Fin (B.flatten S).length → ℂ) → ℂ),
    IsEntire c → IsNormalizedPresentation F ψ ν σ π P → IsNormalizedPresentation F ψ ν τ ξ R →
    (∀ t, P.denAt t • Q.num t = (Q.denAt t * c (u t)) • P.num t) →
    (∀ w, R.denAt w • V.num w = (V.denAt w * c w) • R.num w) →
    ∀ s, Q.IsRegularAt s → V.IsRegularAt (u s) →
    ∃ (E : InducedMap T B π s ξ (u s))
      (D : InducedMap T (permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ s)
        (permutedBlocks τ ξ) (permutedParameter τ (u s))),
      Function.Injective D ∧ D.comp (Q.value s) = (V.value (u s)).comp E

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem refinementScaledValue : RefinementScaledValueStatement.{uF, uV}
    (ψ := ψ) (ν := ν) (π := π) (ξ := ξ) (σ := σ) S := by
  intro v f hf u hchamber hfac P Q R V c hc hP hR hQ hV s hsQ hsV
  let := (T).topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let C := B.flatten S
  let fe := B.flattenBlockEquiv S
  have hi : ∀ i j x, B.index i ((S i).index j x) =
      C.index (fe ⟨i, j⟩) (Fin.cast (flatten_size_symm S ⟨i, j⟩) x) :=
    fun i j x => B.index_index_eq_flatten S ⟨i, j⟩ x
  have hperm : B.blockPermutation σ⁻¹ = C.blockPermutation τ⁻¹ :=
    (blockPermutation_refinedPermutation (B := B) (σ := σ) S).symm
  have hu (t : Fin B.length → ℂ) : u t = fun j => v j + t (fe.symm j).1 :=
    funext fun _ => add_comm _ _
  choose G hG hGL using fun t =>
    exists_shiftedRefinementStageMaps T C B S fe (flatten_size_symm S) (s := t) f (hu t) hf
  obtain ⟨-, hD, hEc, hDc, hsq⟩ := orderedRefinementInducedIntegralSquare T C B S fe
    (flatten_size_symm S) hi σ τ hperm (u := u) G hG
    (fixedRefinementCoefficientMap T C B S fe (flatten_size_symm S) f) hGL ν.val
  obtain ⟨L, e, P₀, hL, hP₀, hrelP⟩ := hP
  obtain ⟨Lf, ef, R₀, hLf, hR₀, hrelR⟩ := hR
  have hRf := exists_normalizingNumerator_mul_denAt_ne_zero hLf hR₀
  let R' := normalizedScale Lf ef R₀ hRf
  have hR'norm := isNormalizedPresentation_normalizedScale hLf hR₀ hRf
  have hcross := normalizedPresentation_cross_eq (P := R) (Q := R')
    ⟨Lf, ef, R₀, hLf, hR₀, hrelR⟩ hR'norm
  have hrelV := scaling_relation_of_cross_eq S R R' V c hc
    hcross hV
  obtain ⟨a, ha⟩ := hP₀
  obtain ⟨b, hb⟩ := hR₀
  obtain ⟨d₁, hd₁⟩ := hchamber b
  obtain ⟨d₂, hd₂⟩ := hfac L e Lf ef hL hLf
  let d := max a (max d₁ d₂)
  let U := convergenceChamber σ d ∩ {t | P.IsRegularAt t}
  have hU : IsOpen U := (isOpen_convergenceChamber σ d).inter
    (isEntire_regularEval T P.den).isOpen_ne_zero
  have hne : U.Nonempty := (isEntire_regularEval T P.den).dense_ne_zero P.den_ne_zero
    |>.inter_open_nonempty (convergenceChamber σ d) (isOpen_convergenceChamber σ d)
      (convergenceChamber_nonempty σ d)
  have h := scaledAffineValueComparison.{uF, max uF uV} (flattenOuter S) v P Q R' V c
    _ _ _ _ hEc hDc hQ hrelV hU hne (fun t ht => ?_) hsQ hsV
  · exact ⟨_, _, hD s, h⟩
  · obtain ⟨ht, htP⟩ := ht
    have hta : t ∈ convergenceChamber σ a :=
      fun ij hij => (le_max_left _ _).trans_lt (ht ij hij)
    have ht₁ : t ∈ convergenceChamber σ d₁ :=
      fun ij hij => ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (ht ij hij)
    have ht₂ : t ∈ convergenceChamber σ d₂ :=
      fun ij hij => ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (ht ij hij)
    obtain ⟨htP₀, hA⟩ := ha t hta
    obtain ⟨htR₀, hAf⟩ := hb _ (hd₁ t ht₁)
    obtain ⟨hnz, hn, hd⟩ := hd₂ t ht₂
    have htR' : R'.IsRegularAt (u t) := by
      change (normalizedScale Lf ef R₀ hRf).denAt (u t) ≠ 0
      rw [normalizedScale_denAt, hn]
      exact mul_ne_zero hnz htR₀
    have hnormP := RationalFamily.value_eq_smul_of_normalizing_relation (hrelP t) hnz htP htP₀
    have hrelR' (w) : (normalizingNumerator T τ Lf w * R₀.denAt w) • R'.num w =
        (R'.denAt w * normalizingDenominator T τ Lf ef w) • R₀.num w := by
      dsimp only [R']
      rw [normalizedScale_denAt, normalizedScale_num, smul_smul]
    have hnormR := RationalFamily.value_eq_smul_of_normalizing_relation (hrelR' (u t))
      (hn.symm ▸ hnz) htR' htR₀
    refine ⟨htP, htR', ?_⟩
    rw [hnormP, hnormR, hn, hd,
      Representation.IntertwiningMap.comp_smul, Representation.IntertwiningMap.smul_comp,
      hsq t _ _ hA hAf]

end Langlands.NormalizedIntertwining
