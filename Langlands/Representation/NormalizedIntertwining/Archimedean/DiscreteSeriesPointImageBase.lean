import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointOrder

/-!
# Base cases of image containment in the discrete-series segment diagram

If the restored segment order is in the strict strip, the inverse shuffle is
regular. The restricted cocycle then factors the reversal through the arrow
from the shuffled source. For a decreasing fine source, the restored order
lies in the strip when there is at most one segment or every segment is a
singleton with centers in the strict strip.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

section InverseShuffle

variable {a : Fˣ} {N : ℕ} {B : BlockShape N} {π : Blocks F B} {κ : Type} [Fintype κ]

/-- Substituting equal permutations in a normalized value preserves its
image in the ambient space of functions. -/
private theorem exists_permutedValue_congr
    (δ δ' σ σ' : Equiv.Perm (Fin B.length)) (hδ : δ = δ') (hσ : σ = σ')
    (θ : (κ → ℂ) → Fin B.length → ℂ) (s : κ → ℂ)
    {A : InducedMap (permutedBlocks δ π) (permutedParameter δ (θ s))
      (permutedBlocks (B := permutedShape B δ) σ (permutedBlocks δ π))
      (permutedParameter (B := permutedShape B δ) σ (permutedParameter δ (θ s)))}
    (hA : IsValueAt (IsRestrictedPresentation
      (IsNormalizedPresentation S a (B := permutedShape B δ) σ (permutedBlocks δ π))
      (fun t => permutedParameter δ (θ t))) s A) :
    ∃ C, IsValueAt (IsRestrictedPresentation
      (IsNormalizedPresentation S a (B := permutedShape B δ') σ' (permutedBlocks δ' π))
      (fun t => permutedParameter δ' (θ t))) s C ∧
      inducedFunctionRange C = inducedFunctionRange A := by
  subst δ'
  subst σ'
  exact ⟨A, hA, rfl⟩

set_option maxHeartbeats 2400000 in
/-- At a regular point of the inverse shuffle, the image of the arrow from the
restored source lies in the image of the arrow from the shuffled source. -/
theorem inducedFunctionRange_subset_of_inverseShuffle_regular
    (hC : RestrictedCocycleFor F S)
    (u w : Equiv.Perm (Fin B.length)) (θ : (κ → ℂ) → Fin B.length → ℂ) (s : κ → ℂ) :
    let B₁ := permutedShape B u⁻¹
    let π₁ := permutedBlocks u⁻¹ π
    let θ₁ := fun t => permutedParameter u⁻¹ (θ t)
    let B₂ := permutedShape B₁ u
    let π₂ := permutedBlocks (B := B₁) u π₁
    let θ₂ := fun t => permutedParameter (B := B₁) u (θ₁ t)
    (∀ i, (π₂ i).IsIrreducibleAdmissible) →
    IsHolomorphicAt (IsRestrictedPresentation
      (IsNormalizedPresentation S a (B := B₂) u⁻¹ π₂) θ₂) s →
    ∀ A₂ A₃,
      IsValueAt (IsRestrictedPresentation
        (IsNormalizedPresentation S a (B := B₂) w π₂) θ₂) s A₂ →
      IsValueAt (IsRestrictedPresentation
        (IsNormalizedPresentation S a (B := B₁) (w * u) π₁) θ₁) s A₃ →
      inducedFunctionRange A₂ ⊆ inducedFunctionRange A₃ := by
  intro B₁ π₁ θ₁ B₂ π₂ θ₂ hπ hreg A₂ A₃ h₂ h₃
  have hsource : u⁻¹ = u⁻¹ * (u * u⁻¹) := by simp
  obtain ⟨A₃', h₃', hRange₃⟩ := exists_permutedValue_congr (π := π)
    u⁻¹ (u⁻¹ * (u * u⁻¹)) (w * u) (w * u) hsource rfl θ s h₃
  have hprod : w = (w * u) * u⁻¹ := by simp [mul_assoc]
  obtain ⟨A₂', h₂', hRange₂⟩ := exists_permutedValue_congr (π := π)
    (u * u⁻¹) (u * u⁻¹) w ((w * u) * u⁻¹) rfl hprod θ s h₂
  have hle := range_le_of_restrictedCocycle hC hπ u⁻¹ (w * u) θ₂ s hreg h₃' h₂'
  intro v hv
  obtain ⟨f, rfl⟩ : v ∈ inducedFunctionRange A₂' := hRange₂.symm ▸ hv
  obtain ⟨g, hg⟩ := hle ⟨f, rfl⟩
  have hmem : (A₂'.1 f : GeneralLinear N F → ℂ) ∈ inducedFunctionRange A₃' :=
    ⟨g, congrArg Subtype.val hg⟩
  exact hRange₃ ▸ hmem

end InverseShuffle

variable {m : ℕ}

/-- For singleton segments, the positions in the fine source have the same
order as the segment centers. -/
theorem segmentParameter_strictStrip_of_singletons (k : Fin m → ℕ) (μ : Fin m → ℂ)
    (hk : ∀ i, k i = 0) (hμ : ∀ i j, i < j → -1 < (μ i - μ j).re) :
    ∀ p q, p < q → -1 < (segmentParameter k μ p - segmentParameter k μ q).re := by
  have hzero (c : Σ i, Fin (k i + 1)) : c.2.val = 0 := by
    have hc := c.2.isLt
    have h := hk c.1
    omega
  have hval (p : Fin (∑ i, (k i + 1))) : ((segmentPosition k).symm p).1.val = p.val := by
    let c := (segmentPosition k).symm p
    calc
      c.1.val = (segmentPosition k c).val := by simp [segmentPosition, hk, hzero c]
      _ = p.val := congrArg Fin.val ((segmentPosition k).apply_symm_apply p)
  have hpar (p : Fin (∑ i, (k i + 1))) :
      segmentParameter k μ p = μ ((segmentPosition k).symm p).1 := by
    simp [segmentParameter, hk, hzero ((segmentPosition k).symm p)]
  intro p q hpq
  rw [hpar p, hpar q]
  apply hμ
  change ((segmentPosition k).symm p).1.val < ((segmentPosition k).symm q).1.val
  rw [hval p, hval q]
  exact hpq

/-- A decreasing fine source with at most one segment already lists that
segment in its original order. -/
theorem eq_one_of_antitone_segmentParameter_of_le_one
    (k : Fin m → ℕ) (μ : Fin m → ℂ) (u : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hm : m ≤ 1) (h : Antitone fun j => (segmentParameter k μ (u j)).re) :
    u = 1 := by
  have hinv : StrictMono (fun j => u⁻¹ j) := by
    intro p q hpq
    obtain ⟨⟨a, c⟩, rfl⟩ := (segmentPosition k).surjective p
    obtain ⟨⟨b, d⟩, rfl⟩ := (segmentPosition k).surjective q
    have hab : a = b := by
      apply Fin.ext
      have ha := a.isLt
      have hb := b.isLt
      omega
    subst b
    apply strictMono_segmentIndices_of_antitone k μ u h a
    change (segmentPosition k ⟨a, c⟩).val < (segmentPosition k ⟨a, d⟩).val at hpq
    change c.val < d.val
    simpa only [segmentPosition, finSigmaFinEquiv_apply, add_lt_add_iff_left] using hpq
  exact inv_eq_one.mp ((Equiv.Perm.monotone_iff _).1 hinv.monotone)

/-- The reversal image is contained in the product image for a decreasing
fine source with at most one segment or with only singleton segments. -/
def DiscreteSeriesSegmentImageBaseCasesFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (x : Fin m → ℝ) (u : Equiv.Perm (Fin (∑ i, (k i + 1)))) (s : Fin m → ℂ),
    let μ : (Fin m → ℂ) → Fin m → ℂ := fun t i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    let B₀ := segmentShape n k
    let w := segmentReversal k
    let π' := permutedBlocks (B := B₀) u⁻¹ (segmentBlocks k π)
    let lam' := fun t => permutedParameter (B := B₀) u⁻¹ (segmentParameter k (μ t))
    let B₂ := permutedShape (permutedShape B₀ u⁻¹) u
    let ρ := permutedBlocks (B := permutedShape B₀ u⁻¹) u π'
    let lam := fun t => permutedParameter (B := permutedShape B₀ u⁻¹) u (lam' t)
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := B₂) w ρ) lam
    let H₃ := IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := permutedShape B₀ u⁻¹) (w * u) π') lam'
    Antitone (fun j => (lam' s j).re) →
    (∀ i j : Fin m, i < j → -1 < (μ s i - μ s j).re) →
    (m ≤ 1 ∨ ∀ i, k i = 0) →
    ∀ A₂ A₃, IsValueAt H₂ s A₂ → IsValueAt H₃ s A₃ →
      inducedFunctionRange A₂ ⊆ inducedFunctionRange A₃

set_option maxHeartbeats 2400000 in
theorem discreteSeries_segmentImageBaseCases
    (hC : RestrictedCocycleFor F S) (hD : DiscreteSeriesStrictStripRegularityFor F S) :
    DiscreteSeriesSegmentImageBaseCasesFor F S := by
  intro c m n k π hπ x u s μ B₀ w π' lam' B₂ ρ lam H₂ H₃ horder hcenter hbase A₂ A₃ h₂ h₃
  have hπρ (j : Fin B₂.length) :
      (ρ j).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (ρ j) y :=
    hπ ((segmentPosition k).symm (u (u⁻¹ j))).1
  have hdiff : Differentiable ℂ lam := by
    refine differentiable_pi.2 fun j => ?_
    simp only [lam, lam', permutedParameter, segmentParameter, μ]
    fun_prop
  have hrestore (j : Fin B₂.length) : lam s j = segmentParameter k (μ s) j := by
    exact congrArg (segmentParameter k (μ s)) (u.apply_symm_apply j)
  have hstrip (i j : Fin B₂.length) (hij : i < j) : -1 < (lam s i - lam s j).re := by
    rw [hrestore i, hrestore j]
    rcases hbase with hm | hk
    · have hu := eq_one_of_antitone_segmentParameter_of_le_one k (μ s) u hm horder
      have hdec : Antitone (fun p => (segmentParameter k (μ s) p).re) := by
        change Antitone (fun p => (segmentParameter k (μ s) (u p)).re) at horder
        simpa [hu] using horder
      have hle := hdec hij.le
      rw [Complex.sub_re]
      linarith
    · exact segmentParameter_strictStrip_of_singletons k (μ s) hk hcenter i j hij
  have hreg := discreteSeries_restrictedHolomorphicAt (a := c) hD hπρ u⁻¹ hdiff s hstrip
  exact inducedFunctionRange_subset_of_inverseShuffle_regular
    (π := segmentBlocks k π) hC u w (fun t => segmentParameter k (μ t)) s
    (fun j => (hπρ j).1) hreg A₂ A₃ h₂ h₃

end Langlands.NormalizedIntertwining.Archimedean
