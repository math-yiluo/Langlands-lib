import Langlands.Representation.Archimedean.CompactCharacterIntertwiner
import Langlands.Representation.Archimedean.CompactCoefficientL2
import Langlands.Representation.RealReductive.CompactCasimirEstimate
import Langlands.Representation.RealReductive.CompactInfinitesimalCharacterFinitenessStatement

/-!
# Finiteness of compact representations at an infinitesimal character
-/

noncomputable section

open Filter Set MeasureTheory Langlands.Analysis Langlands.Archimedean Langlands.LinearLieGroup
open scoped InnerProductSpace ComplexConjugate

namespace Langlands.RealReductive

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G]

private theorem equivalent_of_intertwiner {H J : HilbertRepresentation.{v, w} G}
    [FiniteDimensional ℂ H.Space] [FiniteDimensional ℂ J.Space]
    (hH : H.IsIrreducible) (hJ : J.IsIrreducible) (T : H.Space →ₗ[ℂ] J.Space)
    (hT : ∀ g x, T (H.action g x) = J.action g (T x)) (h : T ≠ 0) :
    H.IsEquivalent J := by
  have hk : LinearMap.ker T = ⊥ := by
    rcases hH.2 (LinearMap.ker T) (LinearMap.ker T).closed_of_finiteDimensional
      (fun g x hx => by
        simp only [LinearMap.mem_ker] at hx ⊢
        rw [hT, hx, map_zero]) with he | he
    · exact he
    · exact (h (LinearMap.ker_eq_top.mp he)).elim
  have hr : LinearMap.range T = ⊤ := by
    rcases hJ.2 (LinearMap.range T) (LinearMap.range T).closed_of_finiteDimensional
      (fun g _ hx => by
        obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
        exact ⟨H.action g y, hT g y⟩) with he | he
    · exact (h (LinearMap.range_eq_bot.mp he)).elim
    · exact he
  exact ⟨(LinearEquiv.ofBijective T
    ⟨LinearMap.ker_eq_bot.mp hk, LinearMap.range_eq_top.mp hr⟩).toContinuousLinearEquiv, hT⟩

section Haar

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private theorem coefficient_product_integral_eq_zero {H J : HilbertRepresentation.{v, w} G}
    [FiniteDimensional ℂ H.Space] [FiniteDimensional ℂ J.Space]
    (hH : H.IsIrreducible) (hJ : J.IsIrreducible) (hU : H.IsUnitary) (hne : ¬ H.IsEquivalent J)
    (x : H.Space) (y : J.Space) :
    ∫ g : G, ⟪H.action g x, x⟫_ℂ * ⟪y, J.action g y⟫_ℂ ∂(compactProbabilityHaar G) = 0 := by
  let μ := compactProbabilityHaar G
  let τ : Representation ℂ G H.Space :=
    { toFun := fun g => (H.action g).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g k => by rw [map_mul]; rfl }
  have hτ (ℓ : H.Space →ₗ[ℂ] ℂ) (v : H.Space) : Continuous fun g => ℓ (τ g v) :=
    ℓ.continuous_of_finiteDimensional.comp
      (H.continuous_action.comp (continuous_id.prodMk continuous_const))
  let ℓ := (innerSL ℂ x).toLinearMap
  let T := compactCharacterIntertwiner μ J.action J.continuous_action τ hτ ℓ y
  have hT : T = 0 := by
    by_contra ht
    apply hne
    exact equivalent_of_intertwiner hH hJ T
      (compactCharacterIntertwiner_apply_action μ J.action J.continuous_action τ hτ ℓ y) ht
  have hcont : Continuous fun g : G => ℓ (τ g⁻¹ x) • J.action g y :=
    ((hτ ℓ x).comp continuous_inv).smul
      (J.continuous_action.comp (continuous_id.prodMk continuous_const))
  have hint := hcont.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have heval : (innerSL ℂ y) (T x) = 0 := by simp [hT]
  change (innerSL ℂ y) (∫ g, ℓ (τ g⁻¹ x) • J.action g y ∂μ) = 0 at heval
  rw [← (innerSL ℂ y).integral_comp_comm hint] at heval
  calc
    _ = ∫ g : G, (innerSL ℂ y) (ℓ (τ g⁻¹ x) • J.action g y) ∂μ := by
      apply integral_congr_ae
      filter_upwards with g
      have h := hU g x (H.action g⁻¹ x)
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h
      have hℓ : ℓ (τ g⁻¹ x) = ⟪H.action g x, x⟫_ℂ := h.symm
      rw [map_smul, hℓ, smul_eq_mul, innerSL_apply_apply]
    _ = 0 := heval

end Haar

private theorem finite_of_orthogonal_of_uniform_pairing {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a : ι → E) (t : E) {δ : ℝ} (hδ : 0 < δ)
    (hn : ∀ i, ‖a i‖ ≤ 1) (ho : Pairwise fun i j => ⟪a i, a j⟫_ℂ = 0)
    (hp : ∀ i, δ ≤ ‖⟪t, a i⟫_ℂ‖) : Finite ι := by
  have hne (i : ι) : 0 < ‖a i‖ := by
    apply norm_pos_iff.mpr
    intro h
    have := hp i
    rw [h, inner_zero_right, norm_zero] at this
    exact hδ.not_ge this
  let b (i : ι) : E := ((‖a i‖⁻¹ : ℝ) : ℂ) • a i
  have horth : Orthonormal ℂ b := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simp [b, norm_smul, Complex.norm_real, inv_mul_cancel₀ (hne i).ne']
    · simp [b, inner_smul_left, inner_smul_right, ho hij]
  have hge (i : ι) : δ ≤ ‖⟪b i, t⟫_ℂ‖ := by
    rw [norm_inner_symm]
    change δ ≤ ‖⟪t, ((‖a i‖⁻¹ : ℝ) : ℂ) • a i⟫_ℂ‖
    rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (hp i).trans (le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ (hne i)).2 (hn i)))
  have hsmall : ∀ᶠ i in cofinite, ‖⟪b i, t⟫_ℂ‖ ^ 2 < δ ^ 2 :=
    (horth.inner_products_summable t).tendsto_cofinite_zero.eventually_lt_const (by positivity)
  have huniv : {i | ¬ ‖⟪b i, t⟫_ℂ‖ ^ 2 < δ ^ 2} = (Set.univ : Set ι) := by
    ext i
    exact iff_true_intro (not_lt_of_ge ((sq_le_sq₀ hδ.le (norm_nonneg _)).2 (hge i)))
  exact Set.finite_univ_iff.mp (huniv ▸ eventually_cofinite.mp hsmall)

variable [IsTopologicalGroup G]
  {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] (R : RealReductiveGroup 𝔸 G)

private theorem exists_unit_harishChandraVector (H : HilbertRepresentation.{v, w} G)
    (hH : H.IsIrreducible) :
    ∃ x : harishChandraSpace R H.toFrechet, ‖harishChandraVector R H x‖ = 1 := by
  have : Nontrivial H.toFrechet.Space := hH.1
  have hne : harishChandraSpace R H.toFrechet ≠ ⊥ := by
    intro h
    have hc := topologicalClosure_harishChandraSpace R H.toFrechet
    have hclosed : IsClosed ((⊥ : Submodule ℂ H.toFrechet.Space) : Set H.toFrechet.Space) := by
      convert (isClosed_singleton : IsClosed ({0} : Set H.toFrechet.Space)) using 1
    rw [h, hclosed.submodule_topologicalClosure_eq] at hc
    exact bot_ne_top hc
  have : Nontrivial (harishChandraSpace R H.toFrechet) :=
    Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨x, hx⟩ := exists_ne (0 : harishChandraSpace R H.toFrechet)
  have hp : ‖harishChandraVector R H x‖ ≠ 0 := by
    intro h
    exact hx (Subtype.ext (norm_eq_zero.mp h))
  refine ⟨((‖harishChandraVector R H x‖⁻¹ : ℝ) : ℂ) • x, ?_⟩
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp]

/-- Every fixed infinitesimal character of a compact real reductive group occurs in
only finitely many equivalence classes of irreducible finite-dimensional unitary
representations. -/
theorem compactInfinitesimalCharacterFiniteness :
    CompactInfinitesimalCharacterFinitenessStatement.{u, v, w} := by
  classical
  intro 𝔸 _ _ _ _ _ G _ _ _ R hcompact χ
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let := moduleNormedRing 𝔸
  have : T2Space G := R.isEmbedding.t2Space
  let μ := compactProbabilityHaar G
  obtain ⟨U, hU, hone, hmove⟩ := exists_uniform_unit_displacement.{u, v, w} χ
  let S := {H : HilbertRepresentation.{v, w} G //
    H.IsIrreducible ∧ H.IsUnitary ∧ FiniteDimensional ℂ H.Space ∧
      HasInfinitesimalCharacterOnHarishChandraModule R H.toFrechet χ}
  let relation : Setoid S :=
    { r := fun H J => H.val.IsEquivalent J.val
      iseqv :=
        { refl := fun H => ⟨ContinuousLinearEquiv.refl ℂ H.val.Space, fun _ _ => rfl⟩
          symm := by
            rintro H J ⟨e, he⟩
            refine ⟨e.symm, fun g x => ?_⟩
            have h := congrArg e.symm (he g (e.symm x))
            simpa using h.symm
          trans := by
            rintro H J L ⟨e, he⟩ ⟨f, hf⟩
            refine ⟨e.trans f, fun g x => ?_⟩
            change f (e (H.val.action g x)) = L.val.action g (f (e x))
            rw [he, hf] } }
  let rep (i : Quotient relation) : S := Quotient.out i
  let H (i : Quotient relation) := (rep i).val
  have hout (i : Quotient relation) : Quotient.mk relation (rep i) = i := Quotient.out_eq i
  have hne (i j : Quotient relation) (hij : i ≠ j) : ¬ (H i).IsEquivalent (H j) := by
    intro h
    exact hij ((hout i).symm.trans ((Quotient.sound h).trans (hout j)))
  choose x hx using fun i => exists_unit_harishChandraVector R (H i) (rep i).2.1
  let v (i : Quotient relation) := harishChandraVector R (H i) (x i)
  let f (i : Quotient relation) (g : G) : ℂ := ⟪v i, (H i).action g (v i)⟫_ℂ
  have hf (i : Quotient relation) : Continuous (f i) :=
    (innerSL ℂ (v i)).continuous.comp
      ((H i).continuous_action.comp (continuous_id.prodMk continuous_const))
  let a (i : Quotient relation) := compactContinuousToL2 (f i) (hf i)
  have hae (i : Quotient relation) : a i =ᵐ[μ] f i := compactContinuousToL2_ae (f i) (hf i)
  have hn (i : Quotient relation) : ‖a i‖ ≤ 1 := by
    have h := Lp.norm_le_of_ae_bound (f := a i) (C := 1) zero_le_one (hae i |>.mono fun g hg => by
      rw [hg]
      exact (norm_inner_le_norm _ _).trans (by
        rw [(H i).norm_action_of_isUnitary (rep i).2.2.1]
        change ‖v i‖ * ‖v i‖ ≤ 1
        rw [show ‖v i‖ = 1 from hx i, one_mul]))
    have hμ : measureUnivNNReal μ = 1 := by
      simp [measureUnivNNReal]
    change ‖a i‖ ≤ (measureUnivNNReal μ : ℝ) ^ (2 : ENNReal).toReal⁻¹ * 1 at h
    simpa [hμ] using h
  have ho : Pairwise fun i j => ⟪a i, a j⟫_ℂ = 0 := by
    intro i j hij
    have : FiniteDimensional ℂ (H i).Space := (rep i).2.2.2.1
    have : FiniteDimensional ℂ (H j).Space := (rep j).2.2.2.1
    rw [L2.inner_def]
    calc
      _ = ∫ g, ⟪(H i).action g (v i), v i⟫_ℂ * ⟪v j, (H j).action g (v j)⟫_ℂ ∂μ := by
        apply integral_congr_ae
        filter_upwards [hae i, hae j] with g hi hj
        rw [hi, hj, RCLike.inner_apply']
        dsimp only [f]
        rw [inner_conj_symm]
      _ = 0 := coefficient_product_integral_eq_zero (rep i).2.1 (rep j).2.1
        (rep i).2.2.1 (hne i j hij) (v i) (v j)
  let δ := μ.real U / 2
  have hδ : 0 < δ := div_pos (ENNReal.toReal_pos (hU.measure_pos μ ⟨1, hone⟩).ne'
    (measure_ne_top μ U)) zero_lt_two
  let t : Lp ℂ 2 μ := indicatorConstLp 2 hU.measurableSet (measure_ne_top μ U) 1
  have hp (i : Quotient relation) : δ ≤ ‖⟪t, a i⟫_ℂ‖ := by
    have hreal (g : G) (hg : g ∈ U) : 1 / 2 ≤ (f i g).re := by
      have hself : ⟪v i, v i⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, show ‖v i‖ = 1 from hx i]
        norm_num
      have hbound : ‖f i g - 1‖ ≤ 1 / 2 := by
        change ‖⟪v i, (H i).action g (v i)⟫_ℂ - 1‖ ≤ 1 / 2
        rw [← hself, ← inner_sub_right]
        exact (norm_inner_le_norm _ _).trans (by
          rw [show ‖v i‖ = 1 from hx i, one_mul]
          exact hmove (H i) (rep i).2.2.1 (rep i).2.2.2.2 (x i) (hx i) g hg)
      have hb := neg_le_of_abs_le ((Complex.abs_re_le_norm (f i g - 1)).trans hbound)
      simp only [Complex.sub_re, Complex.one_re] at hb
      linarith
    have ha : ⟪t, a i⟫_ℂ = ∫ g in U, f i g ∂μ := by
      dsimp only [t]
      rw [L2.inner_indicatorConstLp_one]
      exact integral_congr_ae (ae_restrict_of_ae (hae i))
    have hfi : IntegrableOn (f i) U μ :=
      ((hf i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
    have hle := setIntegral_mono_on (integrable_const (1 / 2 : ℝ)) hfi.re hU.measurableSet hreal
    have hre : δ ≤ (⟪t, a i⟫_ℂ).re := by
      rw [ha]
      change δ ≤ RCLike.re (∫ g in U, f i g ∂μ)
      rw [← integral_re hfi]
      simpa [δ, div_eq_mul_inv, mul_comm] using hle
    exact hre.trans (Complex.re_le_norm _)
  have : Finite (Quotient relation) := finite_of_orthogonal_of_uniform_pairing a t hδ hn ho hp
  let := Fintype.ofFinite (Quotient relation)
  let e := Fintype.equivFin (Quotient relation)
  refine ⟨Fintype.card (Quotient relation), fun j => H (e.symm j), fun j => (rep (e.symm j)).2, ?_⟩
  intro J hJ hunit hfin hχ
  let s : S := ⟨J, hJ, hunit, hfin, hχ⟩
  let i := Quotient.mk relation s
  refine ⟨e i, ?_⟩
  change J.IsEquivalent (H (e.symm (e i)))
  rw [e.symm_apply_apply]
  exact Quotient.exact (hout i).symm

end Langlands.RealReductive
