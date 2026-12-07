import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramReductionProof

/-!
# Image containment for a discrete-series segment diagram

At a regular point, the cocycle factors the value of the composite permutation through
the value of the second permutation. For a discrete-series source satisfying the
strict strip condition, the first arrow is regular along any entire parameter map.
-/

open scoped Topology

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}
  {a : Fˣ} {N : ℕ} {B : BlockShape N} {π : Blocks F B} {κ : Type} [Fintype κ]

/-- The regularity assertion of MW Proposition I.10 for discrete-series blocks. -/
def DiscreteSeriesStrictStripRegularityFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (c : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
    (∀ i j, i < j → -1 < (s i - s j).re) →
    IsNormalizedHolomorphicAt S c σ π s

theorem discreteSeriesStrictStripRegularityFor_of_holomorphy
    (hD : DiscreteSeriesHolomorphyFor F S) : DiscreteSeriesStrictStripRegularityFor F S :=
  fun c N B π hπ σ s hs => (hD c N B π hπ σ s hs).1

/-- The discrete-series strip gives a regular restricted presentation for any
permutation whenever an entire parameter map takes the point into the strip. -/
theorem discreteSeries_restrictedHolomorphicAt (hD : DiscreteSeriesStrictStripRegularityFor F S)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    (σ : Equiv.Perm (Fin B.length)) {θ : (κ → ℂ) → Fin B.length → ℂ}
    (hθ : Differentiable ℂ θ) (s : κ → ℂ)
    (hs : ∀ i j, i < j → -1 < (θ s i - θ s j).re) :
    IsHolomorphicAt (IsRestrictedPresentation (IsNormalizedPresentation S a σ π) θ) s := by
  obtain ⟨P, hP, hPs⟩ := hD a N B π hπ σ (θ s) hs
  obtain ⟨Q, hQ, hQs, _⟩ :=
    exists_restricted_regular (IsNormalizedPresentation S a σ π) θ hθ P hP s hPs
  exact ⟨Q, hQ, hQs⟩

/-- At a point where the first arrow is regular, the restricted cocycle places the
image of the product arrow inside the image of the second arrow. -/
theorem range_le_of_restrictedCocycle (hC : RestrictedCocycleFor F S)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (σ τ : Equiv.Perm (Fin B.length)) (θ : (κ → ℂ) → Fin B.length → ℂ) (s : κ → ℂ)
    (h₁ : IsHolomorphicAt (IsRestrictedPresentation (IsNormalizedPresentation S a σ π) θ) s)
    {A₂ : InducedMap (permutedBlocks σ π) (permutedParameter σ (θ s))
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) τ (permutedParameter σ (θ s)))}
    {A₃ : InducedMap π (θ s) (permutedBlocks (τ * σ) π) (permutedParameter (τ * σ) (θ s))}
    (h₂ : IsValueAt (IsRestrictedPresentation
      (IsNormalizedPresentation S a (B := permutedShape B σ) τ (permutedBlocks σ π))
      (fun t => permutedParameter σ (θ t))) s A₂)
    (h₃ : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation S a (τ * σ) π) θ) s A₃) :
    LinearMap.range A₃.1 ≤ LinearMap.range A₂.1 := by
  obtain ⟨Q₁, hQ₁, hQ₁s⟩ := h₁
  obtain ⟨Q₂, hQ₂, hQ₂s, rfl⟩ := h₂
  obtain ⟨Q₃, hQ₃, hQ₃s, rfl⟩ := h₃
  rw [value_comp_of_restrictedCocycle hC hπ σ τ θ Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃ s hQ₁s hQ₂s hQ₃s]
  rintro _ ⟨f, rfl⟩
  exact ⟨(Q₁.value s).1 f, rfl⟩

/-- The image of an induced map viewed in the shared space of functions on `GL_N(F)`. -/
def inducedFunctionRange {B' : BlockShape N} {π' : Blocks F B'}
    {x : Fin B.length → ℂ} {y : Fin B'.length → ℂ} (A : InducedMap π x π' y) :
    Set (GeneralLinear N F → ℂ) :=
  Set.range fun f => (A.1 f : GeneralLinear N F → ℂ)

omit [MeasurableSpace F] in
/-- On a common induced target, containment of images as functions gives
containment of linear ranges in that target. -/
theorem range_le_of_inducedFunctionRange_subset {B' B'' : BlockShape N}
    {π' : Blocks F B'} {ρ : Blocks F B''}
    {x : Fin B.length → ℂ} {y : Fin B'.length → ℂ} {z : Fin B''.length → ℂ}
    {A : InducedMap π x ρ z} {A' : InducedMap π' y ρ z}
    (h : inducedFunctionRange A ⊆ inducedFunctionRange A') :
    LinearMap.range A.1 ≤ LinearMap.range A'.1 := by
  rintro _ ⟨f, rfl⟩
  obtain ⟨g, hg⟩ := h ⟨f, rfl⟩
  exact ⟨g, Subtype.ext hg⟩

omit [Fintype κ] in
/-- A continuous parameter family taking a point into the strict strip takes
all sufficiently close points into the same strip. -/
theorem eventually_mem_realDifferenceStrip {r : ℕ} {u : (κ → ℂ) → Fin r → ℂ}
    (hu : Continuous u) {s : κ → ℂ} (hs : ∀ i j, i < j → -1 < (u s i - u s j).re) :
    ∀ᶠ t in 𝓝 s, ∀ i j, i < j → -1 < (u t i - u t j).re := by
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  by_cases hij : i < j
  · have hcont : Continuous fun t => (u t i - u t j).re :=
      Complex.continuous_re.comp (((continuous_apply i).comp hu).sub ((continuous_apply j).comp hu))
    have h := (isOpen_lt continuous_const hcont).eventually_mem (hs i j hij)
    exact h.mono fun _ ht _ => ht
  · exact Filter.Eventually.of_forall fun _ h => (hij h).elim

/-- Equal permutations in the source data transport a value and preserve its image
as a set of functions. -/
private theorem exists_permutedValue_of_eq (σ δ ε : Equiv.Perm (Fin B.length)) (h : δ = ε)
    (θ : (κ → ℂ) → Fin B.length → ℂ) (s : κ → ℂ)
    {A : InducedMap (permutedBlocks δ π) (permutedParameter δ (θ s))
      (permutedBlocks (B := permutedShape B δ) σ (permutedBlocks δ π))
      (permutedParameter (B := permutedShape B δ) σ (permutedParameter δ (θ s)))}
    (hA : IsValueAt (IsRestrictedPresentation
      (IsNormalizedPresentation S a (B := permutedShape B δ) σ (permutedBlocks δ π))
      (fun t => permutedParameter δ (θ t))) s A) :
    ∃ C, IsValueAt (IsRestrictedPresentation
      (IsNormalizedPresentation S a (B := permutedShape B ε) σ (permutedBlocks ε π))
      (fun t => permutedParameter ε (θ t))) s C ∧
      inducedFunctionRange C = inducedFunctionRange A := by
  subst ε
  exact ⟨A, hA, rfl⟩

set_option maxHeartbeats 800000 in
/-- Sort the real parts at the chosen point. The image of the arrow from the ordered
source lies in the image of the arrow with the given source and the same terminal data. -/
theorem inducedFunctionRange_sorted_subset (hC : RestrictedCocycleFor F S)
    (hD : DiscreteSeriesStrictStripRegularityFor F S)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    (σ : Equiv.Perm (Fin B.length)) {θ : (κ → ℂ) → Fin B.length → ℂ}
    (hθ : Differentiable ℂ θ) (s : κ → ℂ)
    {A : InducedMap π (θ s) (permutedBlocks σ π) (permutedParameter σ (θ s))}
    (hA : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation S a σ π) θ) s A) :
    let ρ := Tuple.sort fun i => -(θ s i).re
    let π₀ := permutedBlocks ρ⁻¹ π
    let θ₀ := fun t => permutedParameter ρ⁻¹ (θ t)
    ∀ C, IsValueAt (IsRestrictedPresentation
        (IsNormalizedPresentation S a (B := permutedShape B ρ⁻¹) (σ * ρ) π₀) θ₀) s C →
      inducedFunctionRange C ⊆ inducedFunctionRange A := by
  intro ρ π₀ θ₀ C hC₀
  have hθ₀ : Differentiable ℂ θ₀ := by
    refine differentiable_pi.2 fun i => ?_
    exact differentiable_pi.1 hθ (ρ i)
  have hs : Antitone (fun i => (θ₀ s i).re) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun k => -(θ s k).re) hij)
  have hstrip (i j : Fin B.length) (hij : i < j) : -1 < (θ₀ s i - θ₀ s j).re := by
    rw [Complex.sub_re]
    have hle := hs hij.le
    linarith
  have hπ₀ : ∀ i, (π₀ i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π₀ i) x :=
    fun i => hπ (ρ i)
  have hreg := discreteSeries_restrictedHolomorphicAt (a := a) hD hπ₀ ρ hθ₀ s hstrip
  have hA₁ : IsValueAt (IsRestrictedPresentation
      (IsNormalizedPresentation S a (B := permutedShape B 1) σ (permutedBlocks 1 π))
      (fun t => permutedParameter 1 (θ t))) s A := hA
  obtain ⟨A', hA', hImage⟩ :=
    exists_permutedValue_of_eq σ 1 (ρ * ρ⁻¹) (mul_inv_cancel ρ).symm θ s hA₁
  have hsubset :=
    range_le_of_restrictedCocycle hC (fun i => (hπ₀ i).1) ρ σ θ₀ s hreg hA' hC₀
  rintro _ ⟨f, rfl⟩
  obtain ⟨g, hg⟩ := hsubset ⟨f, rfl⟩
  have hmem : (C.1 f : GeneralLinear N F → ℂ) ∈ inducedFunctionRange A' :=
    ⟨g, congrArg Subtype.val hg⟩
  exact hImage ▸ hmem

/-- The inclusion from the segment reversal into the product arrow under a condition
on the fine source parameter and the strict strip condition on the segment centers. -/
def DiscreteSeriesSegmentImageInclusionFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) (SourceCondition : ∀ r : ℕ, (Fin r → ℂ) → Prop) : Prop :=
  ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k)),
    (∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i)) →
    ∀ (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (s : Fin m → ℂ),
    let μ : (Fin m → ℂ) → Fin m → ℂ := fun t i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    let S₀ := segmentShape n k
    let w := segmentReversal k
    let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
    let lam' := fun t => permutedParameter (B := S₀) w'⁻¹ (segmentParameter k (μ t))
    let S₂ := permutedShape (permutedShape S₀ w'⁻¹) w'
    let ρ := permutedBlocks (B := permutedShape S₀ w'⁻¹) w' π'
    let lam := fun t => permutedParameter (B := permutedShape S₀ w'⁻¹) w' (lam' t)
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) w ρ) lam
    let H₃ := IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := permutedShape S₀ w'⁻¹) (w * w') π') lam'
    SourceCondition _ (lam' s) →
    (∀ i j : Fin m, i < j → -1 < (μ s i - μ s j).re) →
    ∀ A₂ A₃, IsValueAt H₂ s A₂ → IsValueAt H₃ s A₃ →
      inducedFunctionRange A₂ ⊆ inducedFunctionRange A₃

set_option maxHeartbeats 2400000 in
/-- To prove the segment-image inclusion at regular values it suffices to prove it
when the real parts in the fine source are weakly decreasing. -/
theorem discreteSeries_segmentImageInclusion_of_ordered (hC : RestrictedCocycleFor F S)
    (hD : DiscreteSeriesStrictStripRegularityFor F S)
    (hOrd : DiscreteSeriesSegmentImageInclusionFor F S
      (fun _ z => Antitone fun j => (z j).re)) :
    DiscreteSeriesSegmentImageInclusionFor F S (fun _ _ => True) := by
  intro c m n k π hπ x J hJ u s μ S₀ w π' lam' S₂ ρ lam H₂ H₃ _ hc A₂ A₃ h₂ h₃
  let r : Equiv.Perm (Fin (∑ i, (k i + 1))) := Tuple.sort fun j => -(lam' s j).re
  let v := u * r
  let B₀ := permutedShape S₀ u⁻¹
  let B₁ := permutedShape B₀ r⁻¹
  let π₀ := permutedBlocks (B := B₀) r⁻¹ π'
  let θ₀ := fun t => permutedParameter (B := B₀) r⁻¹ (lam' t)
  have hθ : Differentiable ℂ lam' := by
    refine differentiable_pi.2 fun j => ?_
    simp only [lam', permutedParameter, segmentParameter, μ]
    fun_prop
  have hθ₀ : Differentiable ℂ θ₀ := by
    refine differentiable_pi.2 fun j => ?_
    exact differentiable_pi.1 hθ (r j)
  have hs : Antitone (fun j => (θ₀ s j).re) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun l => -(lam' s l).re) hij)
  have hstrip (i j : Fin B₁.length) (hij : i < j) : -1 < (θ₀ s i - θ₀ s j).re := by
    rw [Complex.sub_re]
    have hle := hs hij.le
    linarith
  have hπ' : ∀ j, (π' j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π' j) x :=
    fun j => hπ ((segmentPosition k).symm (u j)).1
  have hπ₀ : ∀ j, (π₀ j).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π₀ j) x :=
    fun j => hπ' (r j)
  obtain ⟨P, hP, hPs⟩ := discreteSeries_restrictedHolomorphicAt (a := c)
    hD hπ₀ ((w * u) * r) hθ₀ s hstrip
  have hev : u * u⁻¹ = v * v⁻¹ := (mul_inv_cancel u).trans (mul_inv_cancel v).symm
  obtain ⟨A₂', h₂', hImage⟩ := exists_permutedValue_of_eq (B := S₀) (π := segmentBlocks k π)
    w (u * u⁻¹) (v * v⁻¹) hev (fun t => segmentParameter k (μ t)) s h₂
  have hPval : IsValueAt (IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := B₁) ((w * u) * r) π₀) θ₀) s (P.value s) :=
    ⟨P, hP, hPs, rfl⟩
  have hOrdImage := hOrd c m n k π hπ x J hJ v s hs hc A₂' (P.value s) h₂' hPval
  have hSortImage :=
    inducedFunctionRange_sorted_subset hC hD hπ' (w * u) hθ s h₃ (P.value s) hPval
  intro f hf
  exact hSortImage (hOrdImage (hImage.symm ▸ hf))

set_option maxHeartbeats 2400000 in
/-- The strict strip and the cocycle give the inclusion into the reversal image.
Together with the inclusion for an ordered source, they give equality of images. -/
theorem discreteSeries_segmentImageEq_of_ordered (hC : RestrictedCocycleFor F S)
    (hD : DiscreteSeriesStrictStripRegularityFor F S)
    (hOrd : DiscreteSeriesSegmentImageInclusionFor F S
      (fun _ z => Antitone fun j => (z j).re))
    (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k))
    (hJ : ∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i))
    (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (s : Fin m → ℂ) :
    let μ : (Fin m → ℂ) → Fin m → ℂ := fun t i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    let S₀ := segmentShape n k
    let w := segmentReversal k
    let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
    let lam' := fun t => permutedParameter (B := S₀) w'⁻¹ (segmentParameter k (μ t))
    let S₂ := permutedShape (permutedShape S₀ w'⁻¹) w'
    let ρ := permutedBlocks (B := permutedShape S₀ w'⁻¹) w' π'
    let lam := fun t => permutedParameter (B := permutedShape S₀ w'⁻¹) w' (lam' t)
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) w ρ) lam
    let H₃ := IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := permutedShape S₀ w'⁻¹) (w * w') π') lam'
    (∀ i j, i < j → -1 < (lam' s i - lam' s j).re) →
    (∀ i j : Fin m, i < j → -1 < (μ s i - μ s j).re) →
    ∀ A₂ A₃, IsValueAt H₂ s A₂ → IsValueAt H₃ s A₃ →
      inducedFunctionRange A₂ = inducedFunctionRange A₃ := by
  intro μ S₀ w π' lam' S₂ ρ lam H₂ H₃ ha hc A₂ A₃ h₂ h₃
  have hπ' j : (π' j).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (π' j) y :=
    hπ ((segmentPosition k).symm (w' j)).1
  have hdiff : Differentiable ℂ lam' := by
    refine differentiable_pi.2 fun j => ?_
    simp only [lam', permutedParameter, segmentParameter, μ]
    fun_prop
  have h₁ := discreteSeries_restrictedHolomorphicAt (a := c) hD hπ' w' hdiff s ha
  have hRange := range_le_of_restrictedCocycle hC (fun i => (hπ' i).1) w' w lam' s h₁ h₂ h₃
  refine Set.Subset.antisymm
    (discreteSeries_segmentImageInclusion_of_ordered hC hD hOrd c m n k π hπ x J hJ w' s
      trivial hc A₂ A₃ h₂ h₃) ?_
  rintro _ ⟨f, rfl⟩
  obtain ⟨g, hg⟩ := hRange ⟨f, rfl⟩
  exact ⟨g, congrArg Subtype.val hg⟩

end Langlands.NormalizedIntertwining.Archimedean
