import Langlands.Cohomology.PlaneCoveringCohomology

/-! # Cohomology of finite branched coverings of the plane -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology Set
open Langlands.Cohomology.OpenMayerVietoris Langlands.Topology.PlaneCoveringSheets
open Langlands.Sheaf

set_option autoImplicit false

universe u

namespace Langlands.Cohomology.PlaneBranchedCover

/-- A closed map to the plane with finite fibres, with the covering property away from a
finite set of possible branch values. -/
structure IsFiniteBranchedCover {X : Type u} [TopologicalSpace X] (Ψ : C(X, ℂ)) : Prop where
  isClosedMap : IsClosedMap Ψ
  finite_fibre : ∀ z, (⇑Ψ ⁻¹' {z}).Finite
  exists_branch_set : ∃ B : Set ℂ, B.Finite ∧ IsCoveringMapOn (⇑Ψ) Bᶜ

private def below (ℓ : ℂ →L[ℝ] ℝ) (r : ℝ) : Opens ℂ :=
  ⟨{z | ℓ z < r}, isOpen_lt ℓ.continuous continuous_const⟩

private def above (ℓ : ℂ →L[ℝ] ℝ) (r : ℝ) : Opens ℂ :=
  ⟨{z | r < ℓ z}, isOpen_lt continuous_const ℓ.continuous⟩

private theorem convex_below (ℓ : ℂ →L[ℝ] ℝ) (r : ℝ) : Convex ℝ (below ℓ r : Set ℂ) :=
  convex_halfSpace_lt ℓ.toLinearMap.isLinear r

private theorem convex_above (ℓ : ℂ →L[ℝ] ℝ) (r : ℝ) : Convex ℝ (above ℓ r : Set ℂ) :=
  convex_halfSpace_gt ℓ.toLinearMap.isLinear r

private def ray (ℓ : ℂ →L[ℝ] ℝ) (b : ℂ) : Set ℂ := {z | z.re = b.re ∧ ℓ b ≤ ℓ z}

private theorem isClosed_ray (ℓ : ℂ →L[ℝ] ℝ) (b : ℂ) : IsClosed (ray ℓ b) :=
  (isClosed_eq Complex.continuous_re continuous_const).inter
    (isClosed_le continuous_const ℓ.continuous)

private def slit (V : Opens ℂ) (ℓ : ℂ →L[ℝ] ℝ) (b : ℂ) : Opens ℂ :=
  ⟨(V : Set ℂ) \ ray ℓ b, V.isOpen.sdiff (isClosed_ray ℓ b)⟩

private theorem slit_le (V : Opens ℂ) (ℓ : ℂ →L[ℝ] ℝ) (b : ℂ) : slit V ℓ b ≤ V :=
  fun _ hz => hz.1

private theorem starConvex_slit {V : Opens ℂ} {ℓ : ℂ →L[ℝ] ℝ} {b p : ℂ}
    (hV : Convex ℝ (V : Set ℂ)) (hpV : p ∈ V) (hre : p.re = b.re) (hℓ : ℓ p < ℓ b) :
    StarConvex ℝ p (slit V ℓ b : Set ℂ) := by
  intro z hz a t ha ht hat
  refine ⟨hV hpV hz.1 ha ht hat, ?_⟩
  change z ∈ V ∧ ¬ (z.re = b.re ∧ ℓ b ≤ ℓ z) at hz
  change ¬ ((a • p + t • z).re = b.re ∧ ℓ b ≤ ℓ (a • p + t • z))
  rintro ⟨hrez, hℓz⟩
  have heq : z.re = b.re := by
    by_contra hne
    have ht' : t = 0 := by
      change Complex.reCLM (a • p + t • z) = b.re at hrez
      simp only [map_add, map_smul, smul_eq_mul, Complex.reCLM_apply, hre] at hrez
      have hm : t * (z.re - b.re) = 0 := by nlinarith [congrArg (· * b.re) hat]
      exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hne)
    have ha' : a = 1 := by linarith
    simp [ha', ht', hℓ.not_ge] at hℓz
  have hlt : ℓ z < ℓ b := lt_of_not_ge (fun h => hz.2 ⟨heq, h⟩)
  simp only [map_add, map_smul, smul_eq_mul] at hℓz
  have hpos : 0 < (a * (ℓ b - ℓ p) + t * (ℓ b - ℓ z)) := by
    rcases lt_or_eq_of_le ha with ha' | ha'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (sub_pos.mpr hℓ))
        (mul_nonneg ht (sub_nonneg.mpr hlt.le))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (sub_nonneg.mpr hℓ.le))
        (mul_pos (by linarith) (sub_pos.mpr hlt))
  nlinarith [congrArg (· * ℓ b) hat]

private theorem sheeted_of_convex {X : TopCat.{u}} {Ψ : C(X, ℂ)} {V : Opens ℂ}
    (hV : Convex ℝ (V : Set ℂ)) (hcov : IsCoveringMapOn (⇑Ψ) (V : Set ℂ)) :
    IsSheeted (⇑Ψ) (V : Set ℂ) := by
  refine ⟨Ψ.continuous, V.isOpen, ?_, hcov⟩
  rcases (V : Set ℂ).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · exact ⟨0, by rw [h]; exact starConvex_empty 0⟩
  · exact ⟨a, hV.starConvex ha⟩

private theorem sheeted_slit {X : TopCat.{u}} {Ψ : C(X, ℂ)} {V : Opens ℂ}
    {ℓ : ℂ →L[ℝ] ℝ} {b p : ℂ} (hV : Convex ℝ (V : Set ℂ)) (hpV : p ∈ V)
    (hre : p.re = b.re) (hℓ : ℓ p < ℓ b) (hcov : IsCoveringMapOn (⇑Ψ) ((V : Set ℂ) \ {b})) :
    IsSheeted (⇑Ψ) (slit V ℓ b : Set ℂ) :=
  ⟨Ψ.continuous, (slit V ℓ b).isOpen, ⟨p, starConvex_slit hV hpV hre hℓ⟩,
    fun z hz => hcov z ⟨hz.1, fun h => hz.2 (by simpa only [Set.mem_singleton_iff.mp h] using
        (show b ∈ ray ℓ b from ⟨rfl, le_rfl⟩))⟩⟩

variable {X : TopCat.{u}} {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  (I : InjectiveResolution (LocallyConstantFunctions.sheaf X R M))
  {Ψ : C(X, ℂ)} [T2Space X]

/-- A positive-degree class vanishes above some open neighbourhood of a given base point
when the projection is closed and the fibre is finite. -/
private theorem exists_base_neighbourhood_res_eq_zero (hclosed : IsClosedMap Ψ) {b : ℂ}
    (hfin : (⇑Ψ ⁻¹' {b}).Finite) {V : Opens ℂ} (hb : b ∈ V) (n : ℕ)
    (c : H I (n + 1) (Opens.comap Ψ V)) :
    ∃ (N : Opens ℂ) (hNV : N ≤ V), b ∈ N ∧ res I (n + 1) (Opens.comap_mono Ψ hNV) c = 0 := by
  classical
  let F := ⇑Ψ ⁻¹' {b}
  let U := Opens.comap Ψ V
  have : Finite F := hfin.to_subtype
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨D, hD, hdisj⟩ := hfin.t2_separation
  have heV (e : F) : e.1 ∈ U := by
    change Ψ e.1 ∈ V
    rwa [show Ψ e.1 = b from e.2]
  choose O hOU hmem hzero using fun e : F => exists_res_eq_zero I n c (heV e)
  let W (e : F) : Opens X := O e ⊓ ⟨D e.1, (hD e.1).2⟩
  let P : Opens X := Finset.univ.sup W
  let N : Opens ℂ := V ⊓ ⟨(Ψ '' (P : Set X)ᶜ)ᶜ, (hclosed _ P.isOpen.isClosed_compl).isOpen_compl⟩
  have hFb (e : F) : e.1 ∈ P :=
    Finset.le_sup (f := W) (Finset.mem_univ e) ⟨hmem e, (hD e.1).1⟩
  have hbN : b ∈ N := ⟨hb, fun ⟨x, hx, hxb⟩ => hx (hFb ⟨x, hxb⟩)⟩
  have hNP : Opens.comap Ψ N ≤ P := fun x hx =>
    Classical.byContradiction fun h => hx.2 ⟨x, h, rfl⟩
  refine ⟨N, inf_le_left, hbN, ?_⟩
  refine eq_zero_of_res_of_pairwiseDisjoint I W n Finset.univ ?_ hNP _ ?_
  · intro e _ e' _ hne
    exact (Opens.coe_disjoint.1 (hdisj e.2 e'.2 (fun h => hne (Subtype.ext h)))).mono
      inf_le_right inf_le_right
  · intro e _
    rw [res_comp_apply]
    exact res_eq_zero_of_le I (n + 1) (hOU e) (inf_le_right.trans inf_le_left) c (hzero e)

private theorem eq_zero_of_comap_cover (hfin : ∀ z, (⇑Ψ ⁻¹' {z}).Finite)
    {V A B : Opens ℂ} (hAV : A ≤ V) (hBV : B ≤ V) (hV : V ≤ A ⊔ B)
    (hA : IsSheeted (⇑Ψ) (A : Set ℂ)) (hAB : IsSheeted (⇑Ψ) ((A ⊓ B : Opens ℂ) : Set ℂ))
    (n : ℕ) (c : H I (n + 1) (Opens.comap Ψ V))
    (hc : res I (n + 1) (Opens.comap_mono Ψ hBV) c = 0) : c = 0 :=
  eq_zero_of_sheeted_left I hA hfin hAB inf_le_left rfl (by rw [← map_inf]; rfl)
    (Opens.comap_mono Ψ hAV) (Opens.comap_mono Ψ hBV) (by rw [← map_sup]; exact Opens.comap_mono Ψ hV)
    n c hc

private def verticalOffset (b : ℂ) (s : ℝ) : ℂ := ⟨b.re, b.im + s⟩

private theorem verticalOffset_mem_ball (b : ℂ) {s r : ℝ} (h : |s| < r) :
    verticalOffset b s ∈ Metric.ball b r := by
  have heq : verticalOffset b s - b = (s : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [verticalOffset]
  rwa [Metric.mem_ball, dist_eq_norm, heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- Every positive-degree class on the preimage of a convex open with at most one possible
branch value is zero. -/
theorem oneBranch_eq_zero (hclosed : IsClosedMap Ψ) (hfin : ∀ z, (⇑Ψ ⁻¹' {z}).Finite)
    {V : Opens ℂ} {b : ℂ} (hb : b ∈ V) (hV : Convex ℝ (V : Set ℂ))
    (hcov : IsCoveringMapOn (⇑Ψ) ((V : Set ℂ) \ {b})) (n : ℕ)
    (c : H I (n + 1) (Opens.comap Ψ V)) : c = 0 := by
  obtain ⟨N, hNV, hbN, hcz⟩ := exists_base_neighbourhood_res_eq_zero I hclosed (hfin b) hb n c
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 N.isOpen b hbN
  let ε := ρ / 2
  have hε : 0 < ε := half_pos hρ
  let p := verticalOffset b (-ε / 2)
  have hpN : p ∈ N := hball (verticalOffset_mem_ball b (by dsimp [ε]; rw [abs_of_nonpos (by linarith)]; linarith))
  have hpIm : p.im < b.im := by change b.im + (-ε / 2) < b.im; linarith
  let A := slit V Complex.imCLM b
  let W := V ⊓ ((above Complex.reCLM (b.re - ε) ⊓ below Complex.reCLM (b.re + ε)) ⊓
    above Complex.imCLM (b.im - ε))
  let Q := W ⊓ below Complex.imCLM (b.im + ε)
  let T := W ⊓ above Complex.imCLM (b.im + ε / 2)
  have hW : Convex ℝ (W : Set ℂ) :=
    hV.inter (((convex_above _ _).inter (convex_below _ _)).inter (convex_above _ _))
  have hQ : Convex ℝ (Q : Set ℂ) := hW.inter (convex_below _ _)
  have hT : Convex ℝ (T : Set ℂ) := hW.inter (convex_above _ _)
  have hpW : p ∈ W := by
    refine ⟨hNV hpN, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · change b.re - ε < b.re; linarith
    · change b.re < b.re + ε; linarith
    · change b.im - ε < b.im + (-ε / 2); linarith
  have hQle : Q ≤ N := by
    intro z hz
    have hre : |(z - b).re| < ε := by
      rw [Complex.sub_re, abs_lt]
      have h₁ : b.re - ε < z.re := hz.1.2.1.1
      have h₂ : z.re < b.re + ε := hz.1.2.1.2
      constructor <;> linarith
    have him : |(z - b).im| < ε := by
      rw [Complex.sub_im, abs_lt]
      have h₁ : b.im - ε < z.im := hz.1.2.2
      have h₂ : z.im < b.im + ε := hz.2
      constructor <;> linarith
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt
      ((add_lt_add hre him).trans_le (show ε + ε ≤ ρ by dsimp [ε]; linarith))
  have hTA : IsCoveringMapOn (⇑Ψ) (T : Set ℂ) := by
    intro z hz
    apply hcov z ⟨hz.1.1, ?_⟩
    intro h
    have hlt : b.im + ε / 2 < z.im := hz.2
    rw [Set.mem_singleton_iff.mp h] at hlt
    linarith
  have hWcov : W ≤ T ⊔ Q := by
    intro z hz
    by_cases h : b.im + ε / 2 < z.im
    · exact Opens.mem_sup.mpr (Or.inl ⟨hz, h⟩)
    · exact Opens.mem_sup.mpr (Or.inr ⟨hz, show z.im < b.im + ε by linarith⟩)
  have hcb : res I (n + 1) (Opens.comap_mono Ψ (show W ≤ V from inf_le_left)) c = 0 := by
    refine eq_zero_of_comap_cover I hfin inf_le_left inf_le_left hWcov (sheeted_of_convex hT hTA)
      (sheeted_of_convex (hT.inter hQ) (fun z hz => hTA z hz.1)) n _ ?_
    rw [res_comp_apply]
    exact res_eq_zero_of_le I (n + 1) (Opens.comap_mono Ψ hNV) (Opens.comap_mono Ψ hQle) c hcz
  have hVc : V ≤ A ⊔ W := by
    intro z hz
    by_cases hr : z ∈ ray Complex.imCLM b
    · have h₁ : z.re = b.re := hr.1
      have h₂ : b.im ≤ z.im := hr.2
      refine Opens.mem_sup.mpr (Or.inr ⟨hz, ⟨⟨?_, ?_⟩, ?_⟩⟩)
      · change b.re - ε < z.re; linarith
      · change z.re < b.re + ε; linarith
      · change b.im - ε < z.im; linarith
    · exact Opens.mem_sup.mpr (Or.inl ⟨hz, hr⟩)
  have hAW : A ⊓ W = slit W Complex.imCLM b := by
    ext z
    change ((z ∈ V ∧ z ∉ ray Complex.imCLM b) ∧ z ∈ W) ↔ (z ∈ W ∧ z ∉ ray Complex.imCLM b)
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩⟩
  apply eq_zero_of_comap_cover I hfin (slit_le _ _ _) inf_le_left hVc
    (sheeted_slit hV (hNV hpN) rfl hpIm hcov) _ n c hcb
  rw [hAW]
  exact sheeted_slit hW hpW rfl hpIm (fun z hz => hcov z ⟨hz.1.1, hz.2⟩)

/-- The preimage of a convex open with at most one possible branch value satisfies `Good`.
Finiteness in degree zero uses two opposite slits and the fibre over the branch value. -/
theorem oneBranch_good [Finite M] (hclosed : IsClosedMap Ψ) (hfin : ∀ z, (⇑Ψ ⁻¹' {z}).Finite)
    {V : Opens ℂ} {b : ℂ} (hb : b ∈ V) (hV : Convex ℝ (V : Set ℂ))
    (hcov : IsCoveringMapOn (⇑Ψ) ((V : Set ℂ) \ {b})) : Good I (Opens.comap Ψ V) := by
  have hz := oneBranch_eq_zero I hclosed hfin hb hV hcov
  have : Subsingleton (H I 1 (Opens.comap Ψ V)) :=
    ⟨fun c d => (hz 0 c).trans (hz 0 d).symm⟩
  refine ⟨fun n => hz (n + 1), inferInstance, (finite_H0_iff I _).2 ?_⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 V.isOpen b hb
  let p := verticalOffset b (-(ρ / 2))
  let q := verticalOffset b (ρ / 2)
  have hp : p ∈ V := hball (verticalOffset_mem_ball b (by rw [abs_neg, abs_of_pos (half_pos hρ)]; linarith))
  have hq : q ∈ V := hball (verticalOffset_mem_ball b (by rw [abs_of_pos (half_pos hρ)]; linarith))
  have hpIm : Complex.imCLM p < Complex.imCLM b := by change b.im + -(ρ / 2) < b.im; linarith
  have hqIm : (-Complex.imCLM) q < (-Complex.imCLM) b := by
    change -(b.im + ρ / 2) < -b.im
    linarith
  let A := slit V Complex.imCLM b
  let B := slit V (-Complex.imCLM) b
  have hA := sheeted_slit (b := b) (ℓ := Complex.imCLM) hV hp rfl hpIm (Ψ := Ψ) hcov
  have hB := sheeted_slit (b := b) (ℓ := -Complex.imCLM) hV hq rfl hqIm (Ψ := Ψ) hcov
  have : Finite (LocallyConstant (Opens.comap Ψ A) M) :=
    (finite_H0_iff I _).1 (sheeted_finite_H0 I hA hfin rfl)
  have : Finite (LocallyConstant (Opens.comap Ψ B) M) :=
    (finite_H0_iff I _).1 (sheeted_finite_H0 I hB hfin rfl)
  refine finite_lc_of_cover (Opens.comap_mono Ψ (slit_le V Complex.imCLM b))
    (Opens.comap_mono Ψ (slit_le V (-Complex.imCLM) b)) (hfin b) fun x hx => ?_
  by_cases h : Ψ x ∈ ray Complex.imCLM b
  · by_cases h' : Ψ x ∈ ray (-Complex.imCLM) b
    · have hge : b.im ≤ (Ψ x).im := h.2
      have hle : -b.im ≤ -(Ψ x).im := h'.2
      exact Or.inr (Or.inr (Complex.ext h.1 (by linarith)))
    · exact Or.inr (Or.inl ⟨hx, h'⟩)
  · exact Or.inl ⟨hx, h⟩

private theorem good_of_comap_cover [Finite M] (hfin : ∀ z, (⇑Ψ ⁻¹' {z}).Finite)
    {V A B : Opens ℂ} (hAV : A ≤ V) (hBV : B ≤ V) (hV : V ≤ A ⊔ B)
    (gA : Good I (Opens.comap Ψ A)) (gB : Good I (Opens.comap Ψ B))
    (hAB : IsSheeted (⇑Ψ) ((A ⊓ B : Opens ℂ) : Set ℂ)) : Good I (Opens.comap Ψ V) := by
  have heq : (((Opens.comap Ψ A ⊓ Opens.comap Ψ B) : Opens X) : Set X) =
      Ψ ⁻¹' ((A ⊓ B : Opens ℂ) : Set ℂ) := by rw [← map_inf]; rfl
  exact good_of_le_sup I (Opens.comap_mono Ψ hAV) (Opens.comap_mono Ψ hBV)
    (by rw [← map_sup]; exact Opens.comap_mono Ψ hV) gA gB
    (sheeted_eq_zero I hAB hfin heq) (sheeted_finite_H0 I hAB hfin heq)

private theorem exists_projection_injOn {B : Set ℂ} (hB : B.Finite) :
    ∃ ℓ : ℂ →L[ℝ] ℝ, B.InjOn ℓ := by
  let bad (p : ℂ × ℂ) : ℝ := (p.2.re - p.1.re) / (p.1.im - p.2.im)
  obtain ⟨t, ht⟩ := ((hB.prod hB).image bad).exists_notMem
  refine ⟨Complex.reCLM + t • Complex.imCLM, fun z hz w hw h => ?_⟩
  change z.re + t * z.im = w.re + t * w.im at h
  by_cases him : z.im = w.im
  · exact Complex.ext (by rw [him] at h; linarith) him
  · exfalso
    apply ht
    refine ⟨(z, w), ⟨hz, hw⟩, ?_⟩
    change (w.re - z.re) / (z.im - w.im) = t
    apply (div_eq_iff (sub_ne_zero.mpr him)).2
    linarith [show t * (z.im - w.im) = t * z.im - t * w.im by ring]

private theorem halfPlane_good [Finite M] (hclosed : IsClosedMap Ψ)
    (hfin : ∀ z, (⇑Ψ ⁻¹' {z}).Finite) {B : Set ℂ} (hB : B.Finite)
    (hcov : IsCoveringMapOn (⇑Ψ) Bᶜ) {ℓ : ℂ →L[ℝ] ℝ} (hℓ : B.InjOn ℓ)
    (r : ℝ) : Good I (Opens.comap Ψ (below ℓ r)) := by
  classical
  let values (r : ℝ) := hB.toFinset.filter (fun z => ℓ z < r)
  have mem_values (r : ℝ) (z : ℂ) : z ∈ values r ↔ z ∈ B ∧ ℓ z < r := by
    simp [values]
  refine (measure (fun r => (values r).card)).wf.induction r
    (C := fun r => Good I (Opens.comap Ψ (below ℓ r))) (fun r ih => ?_)
  by_cases hs : (values r).Nonempty
  swap
  · refine sheeted_good I (sheeted_of_convex (convex_below ℓ r) ?_) hfin rfl
    exact fun z hz => hcov z (fun hzB => hs ⟨z, (mem_values r z).2 ⟨hzB, hz⟩⟩)
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (values r) ℓ hs
  obtain ⟨hbB, hbr⟩ := (mem_values r b).1 hb
  have hex : ∃ a : ℝ, a < ℓ b ∧ ∀ z ∈ values r, z ≠ b → ℓ z ≤ a := by
    by_cases h : ((values r).erase b).Nonempty
    · obtain ⟨z, hz, hzmax⟩ := Finset.exists_max_image ((values r).erase b) ℓ h
      have hzr := Finset.mem_of_mem_erase hz
      refine ⟨ℓ z, (hmax _ hzr).lt_of_ne ?_, fun w hw hwb => hzmax _ (Finset.mem_erase.mpr ⟨hwb, hw⟩)⟩
      exact fun he => (Finset.mem_erase.mp hz).1 (hℓ ((mem_values r z).1 hzr).1 hbB he)
    · exact ⟨ℓ b - 1, by linarith, fun z hz hzb => (h ⟨z, Finset.mem_erase.mpr ⟨hzb, hz⟩⟩).elim⟩
  obtain ⟨a, hab, ha⟩ := hex
  let c := (a + ℓ b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < ℓ b := by dsimp [c]; linarith
  have hcr : c < r := hcb.trans hbr
  let P := below ℓ c
  let Q := below ℓ r ⊓ above ℓ a
  have hPc : P ≤ below ℓ r := fun z hz => (show ℓ z < c from hz).trans hcr
  have hPcard : (values c).card < (values r).card := by
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).2 ⟨b, hb, fun h => hcb.not_gt ((mem_values c b).1 h).2⟩
    intro z hz
    obtain ⟨hzB, hzc⟩ := (mem_values c z).1 hz
    exact (mem_values r z).2 ⟨hzB, hzc.trans hcr⟩
  have gP : Good I (Opens.comap Ψ P) := ih c hPcard
  have hQ : Convex ℝ (Q : Set ℂ) := (convex_below ℓ r).inter (convex_above ℓ a)
  have hQcov : IsCoveringMapOn (⇑Ψ) ((Q : Set ℂ) \ {b}) := fun z hz =>
    hcov z (fun hzB => (not_lt_of_ge (ha z ((mem_values r z).2 ⟨hzB, hz.1.1⟩) hz.2)) hz.1.2)
  have gQ : Good I (Opens.comap Ψ Q) := oneBranch_good I hclosed hfin (show b ∈ Q from ⟨hbr, hab⟩) hQ hQcov
  have hPQ : IsSheeted (⇑Ψ) ((P ⊓ Q : Opens ℂ) : Set ℂ) := by
    refine sheeted_of_convex ((convex_below ℓ c).inter hQ) ?_
    intro z hz
    have hzb : z ∉ ({b} : Set ℂ) := fun he => hcb.not_gt (by
      have hzP : ℓ z < c := hz.1
      rwa [Set.mem_singleton_iff.mp he] at hzP)
    exact hQcov z ⟨hz.2, hzb⟩
  refine good_of_comap_cover I hfin hPc inf_le_left ?_ gP gQ hPQ
  intro z hz
  by_cases hzP : ℓ z < c
  · exact Opens.mem_sup.mpr (Or.inl hzP)
  · exact Opens.mem_sup.mpr (Or.inr ⟨hz, hac.trans_le (le_of_not_gt hzP)⟩)

/-- A closed map to the plane with finite fibres that is a covering off a finite set has
constant-coefficient cohomology vanishing above degree one and finite in degrees zero and
one, for finite coefficients and a Hausdorff domain. -/
theorem good_top [Finite M] (hΨ : IsFiniteBranchedCover Ψ) : Good I ⊤ := by
  obtain ⟨B, hB, hcov⟩ := hΨ.exists_branch_set
  have hfin := hΨ.finite_fibre
  obtain ⟨ℓ, hℓ⟩ := exists_projection_injOn hB
  obtain ⟨a, ha⟩ := (hB.image ℓ).bddAbove
  let P := below ℓ (a + 1)
  let Q := above ℓ a
  have hQcov : IsCoveringMapOn (⇑Ψ) (Q : Set ℂ) :=
    fun z hz => hcov z (fun hzB => (not_lt_of_ge (ha ⟨z, hzB, rfl⟩)) hz)
  have gP : Good I (Opens.comap Ψ P) := halfPlane_good I hΨ.isClosedMap hfin hB hcov hℓ _
  have gQ : Good I (Opens.comap Ψ Q) :=
    sheeted_good I (sheeted_of_convex (convex_above ℓ a) hQcov) hfin rfl
  have hPQ : IsSheeted (⇑Ψ) ((P ⊓ Q : Opens ℂ) : Set ℂ) :=
    sheeted_of_convex ((convex_below ℓ (a + 1)).inter (convex_above ℓ a)) (fun z hz => hQcov z hz.2)
  rw [← map_top (Opens.comap Ψ)]
  refine good_of_comap_cover I hfin le_top le_top ?_ gP gQ hPQ
  intro z _
  by_cases hz : ℓ z < a + 1
  · exact Opens.mem_sup.mpr (Or.inl hz)
  · exact Opens.mem_sup.mpr (Or.inr (show a < ℓ z by linarith [le_of_not_gt hz]))

end Langlands.Cohomology.PlaneBranchedCover
