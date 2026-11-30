import Langlands.Global.CompactQuotientFixedLevelFinitenessStatement
import Langlands.Global.AdelicCanonicalL2Smoothing
import Langlands.Analysis.Local.CompactQuotientHilbertSchmidtProof
import Langlands.Analysis.HilbertSchmidtCompactProof
import Langlands.Representation.Archimedean.UnitaryCommutant
import Langlands.Representation.Unitary.IntegratedKernelLocalApproximation
import Mathlib.Topology.UrysohnsLemma

/-! # Proof of the fixed-level, fixed-archimedean-type finiteness on a compact `[G]`

The theorem `compactQuotientFixedLevelFiniteness` proves
`CompactQuotientFixedLevelFinitenessStatement`. The paired Markdown describes the argument. In
each counted member, Schur's lemma normalizes the projection of a finite translate of the given
copy of `σ` to the `L`-fixed vectors into an isometry, which gives a unit vector `e` of the member
with `‖R(g) e - e‖ = ‖σ(g_∞) v₀ - v₀‖` whenever `g_f ∈ L`, for one fixed unit vector `v₀` of
`σ`. One compact integrated operator `R(k)` then moves each of these vectors by at most half its
norm, and a compact operator cannot stay bounded below on an infinite orthonormal family. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj CompactlySupported InnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis

/-- A compact operator on a Hilbert space bounded below by a positive constant on an
orthonormal family forces the family to be finite. -/
theorem finite_of_isCompactOperator_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hT : IsCompactOperator T)
    {J : Type*} {e : J → E} (he : Orthonormal ℂ e) {δ : ℝ} (hδ : 0 < δ)
    (hTe : ∀ i, δ ≤ ‖T (e i)‖) : Finite J := by
  by_contra hfin
  rw [not_finite_iff_infinite] at hfin
  let s : ℕ ↪ J := Infinite.natEmbedding J
  let u : ℕ → E := e ∘ s
  have hu : Orthonormal ℂ u := he.comp s s.injective
  have hmem : ∀ n, T (u n) ∈ closure (T '' Metric.closedBall 0 1) := fun n =>
    subset_closure ⟨u n, by simp [hu.1 n], rfl⟩
  obtain ⟨y, -, φ, hφ, hlim⟩ := (hT.isCompact_closure_image_closedBall 1).tendsto_subseq hmem
  have hzero (z : E) : Tendsto (fun n => inner ℂ (u n) z) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => ‖inner ℂ (u n) z‖ ^ 2) atTop (𝓝 0) :=
      (hu.inner_products_summable (x := z)).tendsto_atTop_zero
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 := h2.sqrt
    simp only [Real.sqrt_zero] at h3
    refine h3.congr fun n => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  have h1 : Tendsto (fun n => inner ℂ (T (u (φ n))) y) atTop (𝓝 (inner ℂ y y)) :=
    hlim.inner tendsto_const_nhds
  have h2 : Tendsto (fun n => inner ℂ (T (u (φ n))) y) atTop (𝓝 0) := by
    refine ((hzero (ContinuousLinearMap.adjoint T y)).comp hφ.tendsto_atTop).congr fun n => ?_
    simp only [Function.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  have hy : y = 0 := inner_self_eq_zero.mp (tendsto_nhds_unique h1 h2)
  have hn : Tendsto (fun n => ‖T (u (φ n))‖) atTop (𝓝 0) := by
    simpa [hy] using hlim.norm
  have : δ ≤ 0 := ge_of_tendsto hn (Eventually.of_forall fun n => hTe _)
  linarith


/-- The orthogonal projection onto a closed subspace commutes with an inner-product-preserving
operator `U` that has a right inverse `U'`, both preserving the subspace. -/
theorem starProjection_comm_of_invariant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : Submodule ℂ E) [V.HasOrthogonalProjection] (U U' : E →L[ℂ] E)
    (hinner : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y) (hUU' : ∀ y, U (U' y) = y)
    (hV : ∀ y ∈ V, U y ∈ V) (hV' : ∀ y ∈ V, U' y ∈ V) (x : E) :
    V.starProjection (U x) = U (V.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hV _ (V.starProjection_apply_mem x))
  intro w hw
  rw [← hUU' w, ← map_sub, hinner]
  exact Submodule.starProjection_inner_eq_zero x _ (hV' w hw)

/-- **Schur normalization.** If `A` is a bounded operator out of a topologically irreducible
unitary representation `ρ` for which `(v, w) ↦ ⟪A v, A w⟫` is `ρ`-invariant, and `A ≠ 0`, then
`A` is a positive multiple of an isometry. -/
theorem exists_norm_eq_mul_of_invariant_inner {Γ H E : Type*} [Group Γ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : Γ →* (H →L[ℂ] H)) (hunit : ∀ g v w, inner ℂ (ρ g v) (ρ g w) = inner ℂ v w)
    (hirr : Langlands.Archimedean.IsTopologicallyIrreducible ρ) (A : H →L[ℂ] E)
    (hA : ∀ g v w, inner ℂ (A (ρ g v)) (A (ρ g w)) = inner ℂ (A v) (A w)) (hA0 : A ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ v, ‖A v‖ = r * ‖v‖ := by
  let B : H →L[ℂ] H := ContinuousLinearMap.adjoint A ∘L A
  have hB (v w : H) : inner ℂ (B v) w = inner ℂ (A v) (A w) := by
    simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  have hρinv (g : Γ) (w : H) : ρ g (ρ g⁻¹ w) = w := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self]
  have hcomm (g : Γ) : Commute B (ρ g) := by
    show B * ρ g = ρ g * B
    refine ContinuousLinearMap.ext fun v => ext_inner_right ℂ fun w => ?_
    calc inner ℂ ((B * ρ g) v) w = inner ℂ (A (ρ g v)) (A (ρ g (ρ g⁻¹ w))) := by
          rw [mul_apply_eq_comp, hB, hρinv]
      _ = inner ℂ (A v) (A (ρ g⁻¹ w)) := hA g v _
      _ = inner ℂ (B v) (ρ g⁻¹ w) := (hB _ _).symm
      _ = inner ℂ (ρ g (B v)) (ρ g (ρ g⁻¹ w)) := (hunit _ _ _).symm
      _ = inner ℂ ((ρ g * B) v) w := by rw [hρinv, mul_apply_eq_comp]
  obtain ⟨c, hc⟩ := Langlands.Archimedean.exists_eq_scalar_of_unitary_commute ρ hunit hirr B hcomm
  have hsq (v : H) : ‖A v‖ ^ 2 = c.re * ‖v‖ ^ 2 := by
    have h2 : ((‖A v‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ c) * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      have e1 : (‖A v‖ : ℂ) ^ 2 = inner ℂ (A v) (A v) := (inner_self_eq_norm_sq_to_K (A v)).symm
      have e2 : (‖v‖ : ℂ) ^ 2 = inner ℂ v v := (inner_self_eq_norm_sq_to_K v).symm
      push_cast
      rw [e1, e2, ← hB, hc, smul_apply, ContinuousLinearMap.id_apply,
        inner_smul_left]
    have h3 := congrArg Complex.re h2
    rwa [Complex.ofReal_re, Complex.re_mul_ofReal, Complex.conj_re] at h3
  obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hA0 (ContinuousLinearMap.ext hne)
  have hpos : 0 < c.re := by
    have h1 : 0 < ‖A v‖ ^ 2 := by positivity
    rw [hsq] at h1
    by_contra hle
    push Not at hle
    nlinarith [sq_nonneg ‖v‖]
  refine ⟨Real.sqrt c.re, Real.sqrt_pos.mpr hpos, fun w => ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg (A w)), hsq, Real.sqrt_mul hpos.le, Real.sqrt_sq (norm_nonneg w)]

end Langlands.Analysis

namespace Langlands.Global.RestrictionSplitCentre

open Langlands.GroupScheme AdelicGroupPoints Langlands.QuotientIntegration

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "E" => Lp ℂ 2 (canonicalMeasure F G)

omit [LocallyOfFiniteType G.X.hom] in
/-- Let `π` be a unitary representation of `G(𝔸_F)` on a complex Hilbert space `Y` and `V` an
irreducible closed invariant subspace of `Y` containing a nonzero vector fixed by `L` and the
image of a linear isometry `f` intertwining a topologically irreducible unitary representation
`ρ` of `G(F_∞)` with `π` restricted to `G(F_∞)`. Then for every `v₀` there is `e ∈ V` with
`‖e‖ = ‖v₀‖` and `‖π(g) e - e‖ = ‖ρ(g_∞) v₀ - v₀‖` for every `g` whose finite component lies in
`L`. -/
theorem exists_fixedLevel_vector (L : Subgroup (FiniteAdelicGroupPoints F G)) {H Y : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (ρ : InfiniteAdelicGroupPoints F G →* (H →L[ℂ] H))
    (hunit : ∀ a v w, inner ℂ (ρ a v) (ρ a w) = inner ℂ v w)
    (hirr : Langlands.Archimedean.IsTopologicallyIrreducible ρ)
    (π : AdelicGroupPoints F G →* (Y →L[ℂ] Y))
    (hπinner : ∀ g (y z : Y), inner ℂ (π g y) (π g z) = inner ℂ y z)
    (V : Submodule ℂ Y) (hVc : IsClosed (V : Set Y))
    (hVinv : ∀ g, ∀ y ∈ V, π g y ∈ V)
    (hVirr : ∀ W : Submodule ℂ Y, W ≤ V → IsClosed (W : Set Y) →
      (∀ g, ∀ y ∈ W, π g y ∈ W) → W = ⊥ ∨ W = V)
    {x : Y} (hxV : x ∈ V) (hx0 : x ≠ 0) (hxL : ∀ b ∈ L, π (ofFinite F G b) x = x)
    (f : H →ₗᵢ[ℂ] Y) (hfV : ∀ v, f v ∈ V)
    (hfρ : ∀ a v, f (ρ a v) = π (ofInfinite F G a) (f v)) (v₀ : H) :
    ∃ e ∈ V, ‖e‖ = ‖v₀‖ ∧ ∀ g, finite F G g ∈ L →
      ‖π g e - e‖ = ‖ρ (infinite F G g) v₀ - v₀‖ := by
  have hπinv : ∀ g (y : Y), π g (π g⁻¹ y) = y := fun g y => by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hdec (g : AdelicGroupPoints F G) :
      π g = π (ofFinite F G (finite F G g)) * π (ofInfinite F G (infinite F G g)) := by
    rw [← map_mul, ofFinite_eq_pair, ofInfinite_eq_pair, pair_mul, one_mul, mul_one,
      pair_projections]
  have hcomm (a : InfiniteAdelicGroupPoints F G) (b : FiniteAdelicGroupPoints F G) (y : Y) :
      π (ofFinite F G b) (π (ofInfinite F G a) y) =
        π (ofInfinite F G a) (π (ofFinite F G b) y) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
      (factors_commute F G a b).eq]
  -- the vectors of `V` fixed by `L`
  obtain ⟨N, hNmem⟩ : ∃ N : Submodule ℂ Y,
      ∀ y, y ∈ N ↔ y ∈ V ∧ ∀ b ∈ L, π (ofFinite F G b) y = y :=
    ⟨{ carrier := {y | y ∈ V ∧ ∀ b ∈ L, π (ofFinite F G b) y = y}
       add_mem' := fun {y z} hy hz =>
         ⟨V.add_mem hy.1 hz.1, fun b hb => by rw [map_add, hy.2 b hb, hz.2 b hb]⟩
       zero_mem' := ⟨V.zero_mem, fun b _ => map_zero _⟩
       smul_mem' := fun c y hy =>
         ⟨V.smul_mem c hy.1, fun b hb => by rw [map_smul, hy.2 b hb]⟩ }, fun y => Iff.rfl⟩
  have hNV : ∀ y ∈ N, y ∈ V := fun y hy => ((hNmem y).mp hy).1
  have hNfix : ∀ y ∈ N, ∀ b ∈ L, π (ofFinite F G b) y = y := fun y hy => ((hNmem y).mp hy).2
  have hNc : IsClosed (N : Set Y) := by
    have h : (N : Set Y) = (V : Set Y) ∩ ⋂ b ∈ L, {y | π (ofFinite F G b) y = y} := by
      ext y
      simp [hNmem]
    rw [h]
    exact hVc.inter (isClosed_biInter fun b _ => isClosed_eq (π _).continuous continuous_id)
  have : CompleteSpace N := hNc.completeSpace_coe
  have hNinv (a : InfiniteAdelicGroupPoints F G) : ∀ y ∈ N, π (ofInfinite F G a) y ∈ N :=
    fun y hy => (hNmem _).mpr ⟨hVinv _ y (hNV y hy), fun b hb => by rw [hcomm, hNfix y hy b hb]⟩
  have hxN : x ∈ N := (hNmem x).mpr ⟨hxV, hxL⟩
  have hNproj (a : InfiniteAdelicGroupPoints F G) (y : Y) :
      N.starProjection (π (ofInfinite F G a) y) = π (ofInfinite F G a) (N.starProjection y) :=
    Langlands.Analysis.starProjection_comm_of_invariant N _ (π (ofInfinite F G a⁻¹))
      (hπinner _) (fun z => by rw [map_inv]; exact hπinv _ z) (hNinv a) (hNinv a⁻¹) y
  -- a finite translate of `f` that is not orthogonal to `x`
  obtain ⟨b, v, hbv⟩ : ∃ b v, inner ℂ x (π (ofFinite F G b) (f v)) ≠ 0 := by
    by_contra hne
    push Not at hne
    let W : Submodule ℂ Y :=
      { carrier := {y | y ∈ V ∧ ∀ g, inner ℂ x (π g y) = 0}
        add_mem' := fun {y z} hy hz => ⟨V.add_mem hy.1 hz.1, fun g => by
          rw [map_add, inner_add_right, hy.2 g, hz.2 g, add_zero]⟩
        zero_mem' := ⟨V.zero_mem, fun g => by rw [map_zero, inner_zero_right]⟩
        smul_mem' := fun c y hy => ⟨V.smul_mem c hy.1, fun g => by
          rw [map_smul, inner_smul_right, hy.2 g, mul_zero]⟩ }
    have hWc : IsClosed (W : Set Y) := by
      have h : (W : Set Y) = (V : Set Y) ∩ ⋂ g, {y | inner ℂ x (π g y) = 0} := by
        ext y
        simp [W]
      rw [h]
      exact hVc.inter (isClosed_iInter fun g =>
        isClosed_eq (continuous_const.inner (π g).continuous) continuous_const)
    have hWinv : ∀ g, ∀ y ∈ W, π g y ∈ W := fun g y hy =>
      ⟨hVinv g y hy.1, fun g' => by rw [← mul_apply_eq_comp, ← map_mul]; exact hy.2 _⟩
    rcases hVirr W (fun y hy => hy.1) hWc hWinv with hW | hW
    · let := hirr.1
      obtain ⟨w, hw⟩ := exists_ne (0 : H)
      have hfw : f w ∈ W := ⟨hfV w, fun g => by
        rw [hdec g, mul_apply_eq_comp, ← hfρ]
        exact hne _ _⟩
      rw [hW] at hfw
      have h0 : f w = 0 := (Submodule.mem_bot ℂ).mp hfw
      exact hw (norm_eq_zero.mp (by rw [← f.norm_map, h0, norm_zero]))
    · have hxW : x ∈ W := by
        rw [hW]
        exact hxV
      have h1 := hxW.2 1
      rw [map_one, one_apply_eq_self, inner_self_eq_zero] at h1
      exact hx0 h1
  -- project a finite translate of `f` to the `L`-fixed vectors of `V`
  obtain ⟨A, hAapp⟩ : ∃ A : H →L[ℂ] Y,
      ∀ w, A w = N.starProjection (π (ofFinite F G b) (f w)) :=
    ⟨N.starProjection ∘L π (ofFinite F G b) ∘L f.toContinuousLinearMap, fun w => rfl⟩
  have hAN (w : H) : A w ∈ N := by
    rw [hAapp]
    exact N.starProjection_apply_mem _
  have hAρ (a : InfiniteAdelicGroupPoints F G) (w : H) :
      A (ρ a w) = π (ofInfinite F G a) (A w) := by
    rw [hAapp, hAapp, hfρ, hcomm, hNproj]
  have hAinner (a : InfiniteAdelicGroupPoints F G) (w w' : H) :
      inner ℂ (A (ρ a w)) (A (ρ a w')) = inner ℂ (A w) (A w') := by
    rw [hAρ, hAρ, hπinner]
  have hA0 : A ≠ 0 := by
    intro h
    apply hbv
    have hx : inner ℂ x (A v) = inner ℂ x (π (ofFinite F G b) (f v)) := by
      rw [hAapp, ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hxN]
    rw [← hx, h, zero_apply, inner_zero_right]
  obtain ⟨r, hr, hAr⟩ :=
    Langlands.Analysis.exists_norm_eq_mul_of_invariant_inner ρ hunit hirr A hAinner hA0
  have hcoef : ‖((r⁻¹ : ℝ) : ℂ)‖ = r⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  refine ⟨((r⁻¹ : ℝ) : ℂ) • A v₀, V.smul_mem _ (hNV _ (hAN v₀)), ?_, fun g hg => ?_⟩
  · rw [norm_smul, hAr, hcoef, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  · have hfix : π g (((r⁻¹ : ℝ) : ℂ) • A v₀) = ((r⁻¹ : ℝ) : ℂ) • A (ρ (infinite F G g) v₀) := by
      rw [hdec g, mul_apply_eq_comp, map_smul, map_smul, ← hAρ, hNfix _ (hAN _) _ hg]
    rw [hfix, ← smul_sub, ← map_sub, norm_smul, hAr, hcoef, ← mul_assoc, inv_mul_cancel₀ hr.ne',
      one_mul]

/-- The finiteness for an arbitrary set `S` of indices of members containing a nonzero `L`-fixed
vector and an isometric `G(F_∞)`-equivariant copy of `σ`. -/
theorem finite_fixedLevel_of_mem (hG : IsConnectedReductive G)
    (hX : CompactSpace (CanonicalQuotient F G)) (L : Subgroup (FiniteAdelicGroupPoints F G))
    (hL : IsOpen (L : Set (FiniteAdelicGroupPoints F G))) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Representation ℂ (InfiniteAdelicGroupPoints F G) H)
    (hσ : Langlands.Analysis.IsIrreducibleSubrepresentation σ ⊤) {I : Type}
    (P : I → Submodule ℂ E)
    (hP : ∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction F G centralSplitTorusCharacter hG) (P i))
    (hPorth : OrthogonalFamily ℂ (fun i => P i) (fun i => (P i).subtypeₗᵢ)) (S : Set I)
    (hS : ∀ i ∈ S, (∃ x ∈ P i, x ≠ 0 ∧ ∀ b ∈ L,
        canonicalL2RightAction F G centralSplitTorusCharacter hG (ofFinite F G b) x = x) ∧
      ∃ f : H →ₗᵢ[ℂ] E, (∀ x : H, f x ∈ P i) ∧
        ∀ (g : InfiniteAdelicGroupPoints F G) (x : H),
          f (σ g x) = canonicalL2RightAction F G centralSplitTorusCharacter hG
            (ofInfinite F G g) (f x)) :
    S.Finite := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · exact Set.finite_empty
  obtain ⟨-, f₀, -, hf₀σ⟩ := hS i₀ hi₀
  let π := canonicalL2BoundedRightAction hG
  have hπnorm : ∀ g (y : E), ‖π g y‖ = ‖y‖ := fun g y => norm_canonicalL2RightAction hG g y
  -- `σ` is unitary, as `f₀` intertwines it with a unitary action
  have hσnorm (a : InfiniteAdelicGroupPoints F G) (v : H) : ‖σ a v‖ = ‖v‖ := by
    rw [← f₀.norm_map (σ a v), hf₀σ, ← f₀.norm_map v]
    exact hπnorm _ _
  let ρ : InfiniteAdelicGroupPoints F G →* (H →L[ℂ] H) :=
    { toFun := fun a => (σ a).mkContinuous 1 fun v => le_of_eq (by rw [one_mul, hσnorm])
      map_one' := by
        ext v
        simp
      map_mul' := fun a a' => by
        ext v
        simp }
  have hunit (a : InfiniteAdelicGroupPoints F G) (v w : H) :
      inner ℂ (ρ a v) (ρ a w) = inner ℂ v w :=
    (LinearMap.norm_map_iff_inner_map_map (ρ a)).mp (hσnorm a) v w
  have hnt : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hσ.2.1 (Subsingleton.elim _ _)
  have hirr : Langlands.Archimedean.IsTopologicallyIrreducible ρ :=
    ⟨hnt, fun W hW hWinv => hσ.2.2.2 W le_top hW hWinv⟩
  -- a unit vector of `H`
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let v₀ : H := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hv₀ : ‖v₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ hw']
  -- one vector of norm one in each counted member
  have hkey : ∀ i ∈ S, ∃ e ∈ P i, ‖e‖ = 1 ∧ ∀ g, finite F G g ∈ L →
      ‖π g e - e‖ = ‖σ (infinite F G g) v₀ - v₀‖ := by
    intro i hi
    obtain ⟨⟨x, hxP, hx0, hxL⟩, f, hfP, hfσ⟩ := hS i hi
    obtain ⟨e, heP, he1, he⟩ := exists_fixedLevel_vector L ρ hunit hirr π
      (inner_canonicalL2RightAction hG) (P i) (hP i).1 (hP i).2.2.1 (hP i).2.2.2 hxP hx0 hxL f
      hfP hfσ v₀
    exact ⟨e, heP, he1.trans hv₀, he⟩
  choose e heP he1 he using hkey
  -- the open neighbourhood of `1` on which these vectors move by less than `1 / 2`
  have hσcont : Continuous fun a : InfiniteAdelicGroupPoints F G => ‖σ a v₀ - v₀‖ := by
    have h : (fun a : InfiniteAdelicGroupPoints F G => ‖σ a v₀ - v₀‖) =
        fun a => ‖π (ofInfinite F G a) (f₀ v₀) - f₀ v₀‖ := by
      funext a
      rw [← f₀.norm_map (σ a v₀ - v₀), map_sub, hf₀σ]
      rfl
    rw [h]
    exact (((continuous_canonicalL2RightAction_orbit hG (f₀ v₀)).comp
      (ofInfinite F G).continuous).sub continuous_const).norm
  let U : Set (AdelicGroupPoints F G) :=
    {g | finite F G g ∈ L ∧ ‖σ (infinite F G g) v₀ - v₀‖ < 1 / 2}
  have hUo : IsOpen U :=
    (hL.preimage (finite F G).continuous).inter
      (isOpen_lt (hσcont.comp (infinite F G).continuous) continuous_const)
  have h1U : (1 : AdelicGroupPoints F G) ∈ U := by
    refine ⟨by rw [map_one]; exact L.one_mem, ?_⟩
    simp
  -- a nonnegative continuous kernel of mass one supported in `U`
  obtain ⟨φ, hφ1, hφc, hφU, hφI⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    isCompact_singleton hUo (Set.singleton_subset_iff.mpr h1U)
  let dg : Measure (AdelicGroupPoints F G) := Measure.haar
  have hφnn : 0 ≤ (φ : AdelicGroupPoints F G → ℝ) := fun g => (hφI g).1
  have hφpos : 0 < ∫ g, φ g ∂dg :=
    φ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hφc hφnn (x := 1)
      (by simp [hφ1 (Set.mem_singleton (1 : AdelicGroupPoints F G))])
  let k : AdelicGroupPoints F G → ℝ := fun g => (∫ g, φ g ∂dg)⁻¹ * φ g
  have hkc : Continuous k := continuous_const.mul φ.continuous
  have hks : HasCompactSupport k :=
    HasCompactSupport.mul_left (f := fun _ => (∫ g, φ g ∂dg)⁻¹) hφc
  have hkI : Integrable k dg := hkc.integrable_of_hasCompactSupport hks
  have hknn : ∀ g, 0 ≤ k g := fun g => mul_nonneg (inv_nonneg.mpr hφpos.le) (hφnn g)
  have hkmass : ∫ g, k g ∂dg = 1 := by
    simp only [k]
    rw [integral_const_mul, inv_mul_cancel₀ hφpos.ne']
  have hksupp : Function.support k ⊆ U := fun g hg =>
    hφU (subset_tsupport _ fun h => hg (by simp [k, h]))
  let kC : C_c(AdelicGroupPoints F G, ℂ) :=
    ⟨⟨fun g => (k g : ℂ), Complex.continuous_ofReal.comp hkc⟩, hks.comp_left Complex.ofReal_zero⟩
  have hkCI : Integrable kC dg := hkI.ofReal
  -- the integrated operator `R(k)` is compact
  let Γ := canonicalRationalSubgroup F G
  have hΓ : IsClosed (Γ : Set (AdelicGroupPoints F G)) :=
    isClosed_canonicalRationalSubgroup F G centralSplitTorusCharacter hG
  let : BorelSpace (CanonicalQuotient F G) :=
    canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  let : IsFiniteMeasure (canonicalMeasure F G) :=
    connectedReductiveQuotientFiniteVolume F G hG _ _
      (isSplitComponent_canonicalRestrictionComponent F G)
  let ν := canonicalSubgroupHaarMeasure F G centralSplitTorusCharacter hG
  let : ν.IsHaarMeasure :=
    canonicalSubgroupHaarMeasure_isHaarMeasure F G centralSplitTorusCharacter hG
  let : SigmaCompactSpace Γ := hΓ.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  let : SigmaFinite ν := inferInstance
  have hπmeas : ∀ y : E, AEStronglyMeasurable (fun g => π g y) dg := fun y =>
    (continuous_canonicalL2RightAction_orbit hG y).aestronglyMeasurable
  have hHS := compactQuotientIntegratedHilbertSchmidt Γ hΓ ν dg (canonicalMeasure F G)
    (canonicalMeasure_isCompatible F G centralSplitTorusCharacter hG) hX π hπnorm hπmeas
    (fun a y => coeFn_rationalQuotientL2RightTranslate F G (canonicalMeasure F G)
      (canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG) a y) kC hkCI
  let T := Langlands.Analysis.integratedIsometricAction dg π hπnorm hπmeas kC hkCI
  have hT : IsCompactOperator T :=
    Langlands.Analysis.OperatorIdeals.hilbertSchmidtCompact E E T hHS
  -- `R(k)` moves each chosen vector by at most `1 / 2`
  have hbound (i : I) (hi : i ∈ S) : 1 / 2 ≤ ‖T (e i hi)‖ := by
    have hclose : ‖T (e i hi) - e i hi‖ ≤ 1 / 2 :=
      Langlands.Analysis.integratedIsometricAction_sub_le_of_nonnegative dg π hπnorm hπmeas k
        hkI hknn hkmass (e i hi) (1 / 2) fun g hg => by
          rw [he i hi g (hksupp hg).1]
          exact (hksupp hg).2.le
    have h := norm_sub_norm_le (e i hi) (T (e i hi))
    rw [he1 i hi, norm_sub_rev] at h
    linarith
  have horth : Orthonormal ℂ fun i : S => e i.1 i.2 := by
    refine ⟨fun i => he1 i.1 i.2, fun i j hij => ?_⟩
    exact hPorth (fun h => hij (Subtype.ext h)) ⟨e i.1 i.2, heP i.1 i.2⟩ ⟨e j.1 j.2, heP j.1 j.2⟩
  have hfin : Finite S := Langlands.Analysis.finite_of_isCompactOperator_orthonormal hT horth
    (by norm_num : (0 : ℝ) < 1 / 2) fun i => hbound i.1 i.2
  exact Set.finite_coe_iff.mp hfin

/-- **Finitely many irreducible summands of fixed level and archimedean type** on a compact
canonical quotient `[G]`. -/
theorem compactQuotientFixedLevelFiniteness : CompactQuotientFixedLevelFinitenessStatement := by
  intro F _ _ G _ _ hG hX L hL H _ _ _ σ hσ I P hP hPorth
  exact finite_fixedLevel_of_mem hG hX L hL σ hσ P hP hPorth _ fun i hi => hi

end Langlands.Global.RestrictionSplitCentre
