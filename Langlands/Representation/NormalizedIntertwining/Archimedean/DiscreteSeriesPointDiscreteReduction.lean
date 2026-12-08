import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointLengthAdditiveQuotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointImageCocycle

/-! # The point reduction with discrete series analytic inputs -/

open scoped Topology

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Analysis.SeveralComplex

attribute [local instance 100] LieRing.ofAssociativeRing

section Descent

variable {F : Type} [RCLike F] {N : ℕ} {B C D A : BlockShape N}
  {π : Blocks F B} {ρ : Blocks F C} {δ : Blocks F D} {J : Blocks F A}
  {ι : Type} [Fintype ι]
  {θ : (ι → ℂ) → Fin B.length → ℂ} {ψ : (ι → ℂ) → Fin C.length → ℂ}
  {η : (ι → ℂ) → Fin D.length → ℂ} {ζ : (ι → ℂ) → Fin A.length → ℂ}

private theorem isRestrictedPresentation_of_cleared
    {κ : Type} [Fintype κ]
    {x : (κ → ℂ) → Fin B.length → ℂ} {y : (κ → ℂ) → Fin D.length → ℂ}
    {IsP : MeromorphicFamily π δ x y → Prop} {u : (ι → ℂ) → κ → ℂ}
    (hu : Differentiable ℂ u)
    {P R : MeromorphicFamily π δ (fun t => x (u t)) (fun t => y (u t))}
    (hR : IsRestrictedPresentation IsP u R)
    (h : ∀ t, R.den t • P.num t = P.den t • R.num t) :
    IsRestrictedPresentation IsP u P := by
  obtain ⟨U, hU, hcont, hdense, hRU⟩ := hR
  let V := U.pullback u hu hdense.nonempty
  refine ⟨U, hU, hcont, hdense, ?_⟩
  change ∀ t, V.den t • P.num t = P.den t • V.num t
  apply P.weighted_num_eq_of_den_smul_eq V R V.den_differentiable P.den_differentiable
  intro t
  have hr : V.den t • R.num t = R.den t • V.num t := hRU t
  calc
    R.den t • (V.den t • P.num t) = V.den t • (R.den t • P.num t) := smul_comm _ _ _
    _ = V.den t • (P.den t • R.num t) := by rw [h t]
    _ = P.den t • (V.den t • R.num t) := smul_comm _ _ _
    _ = P.den t • (R.den t • V.num t) := by rw [hr]
    _ = R.den t • (P.den t • V.num t) := smul_comm _ _ _

private theorem composition_through_embedding_cleared
    {P : MeromorphicFamily π ρ θ ψ} {Q : MeromorphicFamily J δ ζ η}
    {R W : MeromorphicFamily π δ θ η} {U : MeromorphicFamily ρ δ ψ η}
    {E : ∀ t, InducedMap J (ζ t) ρ (ψ t)}
    {T : ∀ t, InducedMap π (θ t) J (ζ t)}
    (hW : W.den = (fun t => P.den t * Q.den t))
    (hWnum : ∀ t, (W.num t).1 = (Q.num t).1.comp (T t).1)
    (hT : ∀ t, (E t).1.comp (T t).1 = (P.num t).1)
    (hQ : ∀ t f, U.den t • (Q.num t).1 f = Q.den t • (U.num t).1 ((E t).1 f))
    (hC : ∀ t, R.den t • (U.num t).1.comp (P.num t).1 = (P.den t * U.den t) • (R.num t).1) :
    ∀ t, R.den t • W.num t = W.den t • R.num t := by
  refine W.weighted_num_eq_of_nonempty_open R R.den_differentiable W.den_differentiable
    (V := {t | U.den t ≠ 0}) (isOpen_ne_fun U.den_differentiable.continuous continuous_const)
    U.den_ne_zero ?_
  intro t ht
  apply smul_right_injective _ ht
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  change U.den t • (R.den t • (W.num t).1 f) =
    U.den t • (W.den t • (R.num t).1 f)
  have hTf : (E t).1 ((T t).1 f) = (P.num t).1 f := LinearMap.congr_fun (hT t) f
  have hCf : R.den t • (U.num t).1 ((P.num t).1 f) =
      (P.den t * U.den t) • (R.num t).1 f := LinearMap.congr_fun (hC t) f
  rw [hWnum, LinearMap.comp_apply, smul_comm (U.den t) (R.den t), hQ, hTf,
    smul_comm (R.den t) (Q.den t), hCf, hW]
  simp only [smul_smul]
  congr 1
  ring

variable [MeasurableSpace F] {S : ParameterSystem F} {c : Fˣ}

set_option maxHeartbeats 2400000 in
private theorem restrictedNormalized_cleared_eq
    (w : Equiv.Perm (Fin B.length)) (hC : RestrictedCocycleAt S c 1 w π)
    (hθ : Differentiable ℂ θ)
    {P R : MeromorphicFamily π (permutedBlocks w π) θ (fun t => permutedParameter w (θ t))}
    (hP : IsRestrictedPresentation (IsNormalizedPresentation S c w π) θ P)
    (hR : IsRestrictedPresentation (IsNormalizedPresentation S c w π) θ R) :
    ∀ t, R.den t • P.num t = P.den t • R.num t := by
  have hparams : ∃ ds, IsBlockParameters S π ds := by
    obtain ⟨_, ⟨ds, _, hds, _, _⟩, _⟩ := hP
    exact ⟨ds, hds⟩
  obtain ⟨ds, hds⟩ := hparams
  let I := (identityPresentation π).pullback θ hθ ⟨0, one_ne_zero⟩
  have hI : IsRestrictedPresentation (IsNormalizedPresentation S c 1 π) θ I :=
    ⟨identityPresentation π, identityPresentation_isNormalized S c π hds, hθ.continuous,
      dense_ne_zero_of_differentiable I.den_differentiable I.den_ne_zero, fun _ => rfl⟩
  intro t
  have hc := hC ι θ I P R hI hP hR t
  apply Subtype.ext
  change R.den t • (P.num t).1 = (1 * P.den t) • (R.num t).1 at hc
  change R.den t • (P.num t).1 = P.den t • (R.num t).1
  simpa only [one_mul] using hc

private theorem reversalNumerator_range_le
    (w : Equiv.Perm (Fin B.length)) (hC : RestrictedCocycleAt S c 1 w π)
    (hθ : Differentiable ℂ θ)
    {P : MeromorphicFamily π (permutedBlocks w π) θ (fun t => permutedParameter w (θ t))}
    (hP : IsRestrictedPresentation (IsNormalizedPresentation S c w π) θ P)
    (hreg : ∀ t, IsHolomorphicAt
      (IsRestrictedPresentation (IsNormalizedPresentation S c w π) θ) t)
    (E : ∀ t, InducedMap J (ζ t) (permutedBlocks w π) (permutedParameter w (θ t)))
    (hImage : ∀ t A, IsValueAt
      (IsRestrictedPresentation (IsNormalizedPresentation S c w π) θ) t A →
      LinearMap.range (E t).1 = LinearMap.range A.1) :
    ∀ t, LinearMap.range (P.num t).1 ≤ LinearMap.range (E t).1 := by
  intro t
  obtain ⟨R, hR, hRt⟩ := hreg t
  rw [hImage t (R.value t) ⟨R, hR, hRt, rfl⟩]
  rintro _ ⟨f, rfl⟩
  have h := restrictedNormalized_cleared_eq w hC hθ hP hR t
  have hf : R.den t • (P.num t).1 f = P.den t • (R.num t).1 f :=
    LinearMap.congr_fun (congrArg Subtype.val h) f
  refine ⟨P.den t • f, ?_⟩
  change (R.den t)⁻¹ • (R.num t).1 (P.den t • f) = (P.num t).1 f
  rw [map_smul, ← hf, inv_smul_smul₀ hRt]

set_option maxHeartbeats 2400000 in
/-- With an everywhere regular first arrow, regularity after restricting the second
arrow to the image of the first gives regularity of the product arrow. -/
theorem restrictedHolomorphicAt_of_composition_through_embedding_discrete
    (hC : DiscreteSeriesRestrictedCocycleFor F S)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    (w σ : Equiv.Perm (Fin B.length)) (hθ : Differentiable ℂ θ)
    (hreg : ∀ t, IsHolomorphicAt
      (IsRestrictedPresentation (IsNormalizedPresentation S c w π) θ) t)
    (E : ∀ t, InducedMap J (ζ t) (permutedBlocks w π) (permutedParameter w (θ t)))
    (e : CompactChart F A →ₗ[ℂ] CompactChart F (permutedShape B w))
    (he : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f))
    (hE : ∀ t, Function.Injective (E t).1)
    (hImage : ∀ t A, IsValueAt
      (IsRestrictedPresentation (IsNormalizedPresentation S c w π) θ) t A →
      LinearMap.range (E t).1 = LinearMap.range A.1)
    {R : MeromorphicFamily π (permutedBlocks (σ * w) π) θ
      (fun t => permutedParameter (σ * w) (θ t))}
    (hR : IsRestrictedPresentation (IsNormalizedPresentation S c (σ * w) π) θ R)
    {U : MeromorphicFamily (permutedBlocks w π) (permutedBlocks (σ * w) π)
      (fun t => permutedParameter w (θ t)) (fun t => permutedParameter (σ * w) (θ t))}
    (hU : IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := permutedShape B w) σ (permutedBlocks w π))
      (fun t => permutedParameter w (θ t)) U)
    {Q : MeromorphicFamily J (permutedBlocks (σ * w) π) ζ
      (fun t => permutedParameter (σ * w) (θ t))}
    (hQ : ∀ t f, U.den t • (Q.num t).1 f = Q.den t • (U.num t).1 ((E t).1 f))
    {s : ι → ℂ} (hQs : Q.IsRegularAt s) :
    IsHolomorphicAt
      (IsRestrictedPresentation (IsNormalizedPresentation S c (σ * w) π) θ) s := by
  obtain ⟨P, hP, hPs⟩ := hreg s
  have hRange := reversalNumerator_range_le w (hC c N B π hπ 1 w) hθ hP hreg E hImage
  obtain ⟨W, T, hWs, hW, hWnum, hT⟩ := exists_regular_composition_through_embedding
    P Q (fun i => (hπ (w⁻¹ i)).1.2) E e he hE hRange hPs hQs
  have hcomp := hC c N B π hπ w σ ι θ P U R hP hU hR
  have hcleared := composition_through_embedding_cleared hW hWnum hT hQ hcomp
  exact ⟨W, isRestrictedPresentation_of_cleared hθ hR hcleared, hWs⟩

end Descent

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private theorem discrete_restrictedHolomorphicAt_of_nonnegative_inversions
    (hT : DiscreteSeriesInversionHolomorphyFor F S (Set.Ici 0)) {c : Fˣ} {N : ℕ} {B : BlockShape N}
    {ρ : Blocks F B} (hρ : ∀ i, (ρ i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (ρ i) x)
    (τ : Equiv.Perm (Fin B.length)) {m : ℕ} {θ : (Fin m → ℂ) → Fin B.length → ℂ}
    (hθ : Differentiable ℂ θ) (s : Fin m → ℂ)
    (hs : ∀ p ∈ permutationInversions B.length τ, 0 ≤ (θ s p.1 - θ s p.2).re) :
    IsHolomorphicAt (IsRestrictedPresentation (IsNormalizedPresentation S c τ ρ) θ) s := by
  obtain ⟨P, hP, hPs⟩ := hT c N B ρ hρ τ (θ s) hs
  obtain ⟨Q, hQ, hQs, _⟩ :=
    exists_restricted_regular (IsNormalizedPresentation S c τ ρ) θ hθ P hP s hPs
  exact ⟨Q, hQ, hQs⟩

/-- In the discrete series segment diagram the closed inversion cone gives regularity of
the reversal at every parameter. Under condition (b) it gives a common regular
point for the cross-segment operator and the full composition. -/
theorem discreteSeries_reversal_and_crossSegment_regularLocus
    (hT : DiscreteSeriesInversionHolomorphyFor F S (Set.Ici 0)) (c : Fˣ) {m : ℕ} (n k : Fin m → ℕ)
    (π : ∀ i, Block F (n i + 1))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    (x : Fin m → ℝ) (σ w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hσ : ∀ (i : Fin m) (a b : Fin (k i + 1)), a < b →
      σ (segmentPosition k ⟨i, a⟩) < σ (segmentPosition k ⟨i, b⟩)) :
    let μ : (Fin m → ℂ) → Fin m → ℂ := fun t i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    let S₀ := segmentShape n k
    let w := segmentReversal k
    let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
    let lam' := fun t => permutedParameter (B := S₀) w'⁻¹ (segmentParameter k (μ t))
    let S₂ := permutedShape (permutedShape S₀ w'⁻¹) w'
    let ρ := permutedBlocks (B := permutedShape S₀ w'⁻¹) w' π'
    let lam := fun t => permutedParameter (B := permutedShape S₀ w'⁻¹) w' (lam' t)
    let S₃ := permutedShape S₂ w
    let wρ := permutedBlocks (B := S₂) w ρ
    let wlam := fun t => permutedParameter (B := S₂) w (lam t)
    (∀ s, IsHolomorphicAt
      (IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) w ρ) lam) s) ∧
      ∃ s, IsHolomorphicAt
        (IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₃) σ wρ) wlam) s ∧
        IsHolomorphicAt
          (IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) (σ * w) ρ) lam) s := by
  intro μ S₀ w π' lam' S₂ ρ lam S₃ wρ wlam
  have hlam (t : Fin m → ℂ) (i : Fin (∑ j, (k j + 1))) :
      lam t i = segmentParameter k (μ t) i := by
    exact congrArg (segmentParameter k (μ t)) (w'.apply_symm_apply i)
  have hρ (i : Fin S₂.length) : (ρ i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (ρ i) x :=
    hπ ((segmentPosition k).symm (w' (w'⁻¹ i))).1
  have hwρ (i : Fin S₃.length) : (wρ i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (wρ i) x :=
    hρ (w⁻¹ i)
  have hdiff : Differentiable ℂ lam := by
    refine differentiable_pi.2 fun i => ?_
    change Fin (∑ j, (k j + 1)) at i
    simp only [hlam, segmentParameter, μ]
    fun_prop
  have hwdiff : Differentiable ℂ wlam :=
    differentiable_pi.2 fun i => differentiable_pi.1 hdiff (w⁻¹ i)
  constructor
  · intro s
    apply discrete_restrictedHolomorphicAt_of_nonnegative_inversions hT hρ w hdiff s
    intro p hp
    change Fin (∑ i, (k i + 1)) × Fin (∑ i, (k i + 1)) at p
    rw [hlam, hlam]
    exact zero_le_one.trans (segmentParameter_reversal_gap k (μ s) p hp)
  · obtain ⟨t, ht⟩ := exists_segmentParameter_reversal_separated n k σ hσ
    let s (i : Fin m) := t i - ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    have hμ : μ s = t := by
      funext i
      exact sub_add_cancel _ _
    refine ⟨s, discrete_restrictedHolomorphicAt_of_nonnegative_inversions hT hwρ σ hwdiff s ?_,
      discrete_restrictedHolomorphicAt_of_nonnegative_inversions hT hρ (σ * w) hdiff s ?_⟩
    · intro p hp
      change Fin (∑ i, (k i + 1)) × Fin (∑ i, (k i + 1)) at p
      change 0 ≤ (lam s (w⁻¹ p.1) - lam s (w⁻¹ p.2)).re
      rw [hlam, hlam, hμ]
      exact zero_le_one.trans (ht p hp)
    · intro p hp
      change Fin (∑ i, (k i + 1)) × Fin (∑ i, (k i + 1)) at p
      rw [hlam, hlam, hμ]
      obtain ⟨hp₁, hp₂⟩ := (mem_permutationInversions_iff _ _ _).mp hp
      apply zero_le_one.trans
      by_cases hw : w p.2 < w p.1
      · exact segmentParameter_reversal_gap k t p
          ((mem_permutationInversions_iff _ _ _).mpr ⟨hp₁, hw⟩)
      · have hwlt : w p.1 < w p.2 :=
          lt_of_le_of_ne (le_of_not_gt hw) fun h => (ne_of_lt hp₁) (w.injective h)
        have hσinv : (w p.1, w p.2) ∈ permutationInversions (segmentShape n k).length σ :=
          (mem_permutationInversions_iff _ _ _).mpr ⟨hwlt, hp₂⟩
        have hgap := ht (w p.1, w p.2) hσinv
        change 1 ≤ (segmentParameter k t (w.symm (w p.1)) -
          segmentParameter k t (w.symm (w p.2))).re at hgap
        simpa only [Equiv.symm_apply_apply] using hgap

set_option maxHeartbeats 3200000 in
/-- The point assertions follow from the ordered-source image inclusion and
the analytic implication for the segment quotient. -/
theorem discreteSeriesSegmentDiagramAtPointFor_of_ordered_discrete
    (hC : DiscreteSeriesRestrictedCocycleFor F S) (hD : DiscreteSeriesStrictStripRegularityFor F S)
    (hT : DiscreteSeriesInversionHolomorphyFor F S (Set.Ici 0))
    (hRealization : DiscreteSeriesSegmentRealizationFor F S)
    (hOrd : DiscreteSeriesSegmentImageInclusionFor F S (fun _ z => Antitone fun j => (z j).re))
    (hQuot : DiscreteSeriesQuotientRegularityViaImagesFor F S) :
    DiscreteSeriesSegmentDiagramAtPointFor F S := by
  intro c m n k π hπ x J hJ σ w' s μ S₀ SJ w π' lam' S₂ ρ lam S₃ wρ wlam H₂ H₃ H₄ H₆ ha hb hc
  have hImage t := discreteSeries_segmentImageEq_of_ordered_discrete hC hD hOrd c m n k π hπ x J hJ w' t
  have hπ' j : (π' j).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (π' j) y :=
    hπ ((segmentPosition k).symm (w' j)).1
  have hρ j : (ρ j).IsIrreducibleAdmissible ∧ ∃ y : ℝ, IsDiscreteSeriesBlock S (ρ j) y :=
    hπ' (w'⁻¹ j)
  have hμ : Differentiable ℂ μ := by
    refine differentiable_pi.2 fun j => ?_
    simp only [μ]
    fun_prop
  have hlam' : Differentiable ℂ lam' := by
    refine differentiable_pi.2 fun j => ?_
    simp only [lam', permutedParameter, segmentParameter, μ]
    fun_prop
  have hlam : Differentiable ℂ lam :=
    differentiable_pi.2 fun j => differentiable_pi.1 hlam' (w'⁻¹ j)
  obtain ⟨_, t, ⟨U, hU, _⟩, R, hR, _⟩ :=
    discreteSeries_reversal_and_crossSegment_regularLocus hT c n k π hπ x σ w' hb
  obtain ⟨hreg₂, E₀, ⟨e₀, he₀⟩, hE₀, hE₀image⟩ := hRealization c m n k π hπ x J hJ w'
  obtain ⟨P₃, hP₃, hP₃s⟩ := discreteSeries_restrictedHolomorphicAt (a := c)
    hD hπ' (w * w') hlam' s ha
  obtain ⟨P₅, hP₅, hP₅s⟩ := discreteSeries_restrictedHolomorphicAt (a := c)
    hD hπ' (σ * (w * w')) hlam' s ha
  have hQuotReg
      (E : ∀ t : Fin m → ℂ, InducedMap (B := SJ) J t (B' := S₃) wρ (wlam t))
      (e : CompactChart F SJ →ₗ[ℂ] CompactChart F S₃)
      (he : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f))
      (hE : ∀ t, Function.Injective (E t).1)
      (hEimage : ∀ t A, IsValueAt H₂ t A → LinearMap.range (E t).1 = LinearMap.range A.1) :
      IsHolomorphicAt (IsPresentationThroughInducedMap H₆ E) s := by
    have hP₃reg : ∀ᶠ t in 𝓝 s, P₃.IsRegularAt t :=
      (isOpen_ne_fun P₃.den_differentiable.continuous continuous_const).eventually_mem hP₃s
    have hsurj : ∀ᶠ t in 𝓝 s, LinearMap.range (P₃.num t).1 = LinearMap.range (E t).1 := by
      filter_upwards [eventually_mem_realDifferenceStrip hlam'.continuous ha,
        eventually_mem_realDifferenceStrip hμ.continuous hc, hP₃reg] with t hat hct hP₃t
      obtain ⟨P₂, hP₂, hP₂t⟩ := hreg₂ t
      have hA₂ : IsValueAt H₂ t (P₂.value t) := ⟨P₂, hP₂, hP₂t, rfl⟩
      have hA₃ : IsValueAt H₃ t (P₃.value t) := ⟨P₃, hP₃, hP₃t, rfl⟩
      have him := hImage t hat hct _ _ hA₂ hA₃
      have hr := le_antisymm (range_le_of_inducedFunctionRange_subset him.le)
        (range_le_of_inducedFunctionRange_subset him.ge)
      rw [hEimage t _ hA₂, hr]
      change LinearMap.range (P₃.num t).1 = LinearMap.range ((P₃.den t)⁻¹ • (P₃.num t).1)
      exact (LinearMap.range_smul _ _ (inv_ne_zero hP₃t)).symm
    exact hQuot c m n k π hπ x J hJ σ w' s hb P₃ P₅ hP₃s hP₅s E e he hE hsurj ⟨U, hU⟩
      (fun V hV => hC c _ _ π' hπ' (w * w') σ (Fin m) lam' P₃ V P₅ hP₃ hV hP₅)
  refine ⟨?_, ?_, ?_⟩
  · intro A₂ A₃ hA₂ hA₃
    have him := hImage s ha hc A₂ A₃ hA₂ hA₃
    constructor
    · intro f
      have hf : (A₃.1 f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) ∈
          inducedFunctionRange A₃ := ⟨f, rfl⟩
      obtain ⟨g, hg⟩ := him.ge hf
      exact ⟨g, hg⟩
    · intro g
      have hg : (A₂.1 g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) ∈
          inducedFunctionRange A₂ := ⟨g, rfl⟩
      obtain ⟨f, hf⟩ := him.le hg
      exact ⟨f, hf.symm⟩
  · obtain ⟨Q, ⟨V, hV, hQV⟩, hQs⟩ := hQuotReg E₀ e₀ he₀ hE₀ hE₀image
    exact restrictedHolomorphicAt_of_composition_through_embedding_discrete
      hC hρ w σ hlam hreg₂ E₀ e₀ he₀ hE₀ hE₀image hR hV hQV hQs
  · intro E hChart hE hEimage
    obtain ⟨e, he⟩ := hChart
    obtain ⟨Q, ⟨V, hV, hQV⟩, hQs⟩ := hQuotReg E e he hE hEimage
    exact ⟨Q, ⟨V, hV, fun t f => congrArg Subtype.val (hQV t f)⟩, hQs⟩

/-- The complex point assertions follow from the reversal realization and the
image inclusion for a decreasing fine source. -/
def ComplexDiscreteSeriesPointReductionStatement : Prop :=
  DiscreteSeriesSegmentRealizationFor ℂ complexParameterSystem →
    DiscreteSeriesSegmentImageInclusionFor ℂ complexParameterSystem (fun _ z => Antitone fun j => (z j).re) →
    DiscreteSeriesSegmentDiagramAtPointFor ℂ complexParameterSystem

theorem complexDiscreteSeriesPointReduction : ComplexDiscreteSeriesPointReductionStatement := by
  intro hRealization hOrd
  refine discreteSeriesSegmentDiagramAtPointFor_of_ordered_discrete
    complexDiscreteSeriesRestrictedCocycle complexDiscreteSeriesStrictStripRegularity
    ?_ hRealization hOrd discreteSeriesQuotientRegularityViaImages.2
  intro a N B π hπ σ s hs
  refine discreteSeriesInversionHalfPlane.1 a N B π hπ σ s fun ij hij => ?_
  exact lt_of_lt_of_le (show (-1 : ℝ) < 0 by norm_num) (hs ij hij)

end Langlands.NormalizedIntertwining.Archimedean
