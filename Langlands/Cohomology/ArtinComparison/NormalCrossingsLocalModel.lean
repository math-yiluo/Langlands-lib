import Langlands.Cohomology.ArtinComparison.EtaleCoordinateValues
import Langlands.AlgebraicGeometry.PointManifold.Analytic.RegularC2Families

/-! # Local models of strict normal crossings complements

Let `j : X ⟶ R` be an open immersion of complex schemes whose image is the complement of a
strict normal crossings divisor, written near a point of `R` in étale coordinates
`v₁, …, vₙ` on a Zariski open `W`. This file describes the complex points near such a point:
the image of `X(ℂ)` is the locus where the coordinates `vᵢ` with `i ∈ s` do not vanish, the
coordinates pull back to étale coordinates on `j⁻¹(W)`, and holomorphic functions are analytic
functions of the coordinates. -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Set Filter Topology

namespace Langlands.Cohomology.ArtinComparison

open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold
open Langlands.AlgebraicGeometry (IsStrictNormalCrossingsComplement)

variable {X R : Over (Spec (CommRingCat.of ℂ))} {n : ℕ}

/-! ### Restrictions of sections -/

section Restriction

theorem appLE_congr_hom {Z Y : Scheme} {f g : Z ⟶ Y} (h : f = g) (U : Y.Opens) (O : Z.Opens)
    (e : O ≤ g ⁻¹ᵁ U) : f.appLE U O (h ▸ e) = g.appLE U O e := by
  subst h
  rfl

theorem appTop_appLE_ι {Z Y : Scheme} {W : Y.Opens} (g : Z ⟶ W.toScheme) (b : Γ(Y, W))
    (e : ⊤ ≤ (g ≫ W.ι) ⁻¹ᵁ W) :
    g.appTop (W.ι.appLE W ⊤ W.ι_preimage_self.ge b) = (g ≫ W.ι).appLE W ⊤ e b := by
  have h := congrArg (fun φ => φ b) (Scheme.Hom.appLE_comp_appLE g W.ι W ⊤ (g ⁻¹ᵁ ⊤)
    W.ι_preimage_self.ge le_rfl)
  simp only [CommRingCat.comp_apply, ← Scheme.Hom.app_eq_appLE] at h
  exact h

theorem localValue_prod {T : Over (Spec (CommRingCat.of ℂ))} {U : T.left.Opens} {ι : Type*}
    (s : Finset ι) (a : ι → Γ(T.left, U)) {p : RationalPoint ℂ T}
    (hp : p.left (IsLocalRing.closedPoint ℂ) ∈ U) :
    localValue T U (∏ i ∈ s, a i) p = ∏ i ∈ s, localValue T U (a i) p := by
  rw [localValue_of_mem _ hp, map_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ => (localValue_of_mem _ hp).symm

end Restriction

/-! ### Complex points in the image of an open immersion -/

section Image

variable (j : X ⟶ R) [IsOpenImmersion j.left]

theorem mem_range_complexPointMap_iff (y : complexPoints R) :
    y ∈ range ((schemePointTopCatFunctor ℂ ℂ).map j) ↔
      ((rationalPointEquiv ℂ R).symm y).left (IsLocalRing.closedPoint ℂ) ∈ j.left.opensRange := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨x', rfl⟩ := (rationalPointEquiv ℂ X).surjective x
    change ((rationalPointEquiv ℂ R).symm (rationalPointEquiv ℂ X x' ≫ j)).left
      (IsLocalRing.closedPoint ℂ) ∈ j.left.opensRange
    rw [← rationalPointEquiv_natural, Equiv.symm_apply_apply]
    exact ⟨_, rfl⟩
  · intro hy
    set p := (rationalPointEquiv ℂ R).symm y with hp
    have hr : Set.range (rationalPointEquiv ℂ R p).left ⊆ j.left.opensRange := by
      rw [range_subset_open_iff_closedPoint, rationalPointEquiv_left]
      exact hy
    rw [rationalPointEquiv_left, Scheme.Hom.coe_opensRange] at hr
    let l := IsOpenImmersion.lift j.left p.left hr
    have hl : l ≫ j.left = p.left := IsOpenImmersion.lift_fac _ _ _
    let x' : RationalPoint ℂ X := Over.homMk l (by
      change l ≫ X.hom = 𝟙 _
      rw [← Over.w j, ← Category.assoc, hl]
      exact Over.w p)
    refine ⟨rationalPointEquiv ℂ X x', ?_⟩
    change rationalPointEquiv ℂ X x' ≫ j = y
    have hx : x' ≫ j = p := Over.OverMorphism.ext hl
    rw [← rationalPointEquiv_natural, hx, hp]
    exact (rationalPointEquiv ℂ R).apply_symm_apply y

/-- Near a point of `W`, the complex points in the image of `j` are those where the boundary
coordinates do not vanish. -/
theorem mem_range_iff_etaleCoordinateValues_ne_zero {W : R.left.Opens}
    {v : Fin n → Γ(W.toScheme, ⊤)} {s : Finset (Fin n)}
    (hW : W.ι ⁻¹ᵁ j.left.opensRange = W.toScheme.basicOpen (∏ i ∈ s, v i))
    {y : complexPoints R}
    (hy : ((rationalPointEquiv ℂ R).symm y).left (IsLocalRing.closedPoint ℂ) ∈ W) :
    y ∈ range ((schemePointTopCatFunctor ℂ ℂ).map j) ↔
      ∀ i ∈ s, etaleCoordinateValues W v y i ≠ 0 := by
  rw [mem_range_complexPointMap_iff]
  obtain ⟨r, hr⟩ := exists_rationalPoint_lift W _ hy
  have hval (i : Fin n) : etaleCoordinateValues W v y i = localValue (openOver ℂ R W) ⊤ (v i) r := by
    have h := localValue_appLE (openOverι ℂ R W) (U := W) (W := ⊤) W.ι_preimage_self.ge
      ((sectionsCoordEquiv W).symm (v i)) (p := r) (TopologicalSpace.Opens.mem_top _)
    refine (congrArg (fun z => localValue R W ((sectionsCoordEquiv W).symm (v i)) z) hr.symm).trans
      (h.symm.trans ?_)
    exact congrArg (fun a => localValue (openOver ℂ R W) ⊤ a r)
      ((sectionsCoordEquiv W).apply_symm_apply (v i))
  rw [← hr]
  calc (r ≫ openOverι ℂ R W).left (IsLocalRing.closedPoint ℂ) ∈ j.left.opensRange
      ↔ r.left (IsLocalRing.closedPoint ℂ) ∈ W.ι ⁻¹ᵁ j.left.opensRange := Iff.rfl
    _ ↔ r.left (IsLocalRing.closedPoint ℂ) ∈ W.toScheme.basicOpen (∏ i ∈ s, v i) := by rw [hW]
    _ ↔ localValue (openOver ℂ R W) ⊤ (∏ i ∈ s, v i) r ≠ 0 :=
      mem_basicOpen_iff_localValue_ne_zero (T := openOver ℂ R W) _ r
    _ ↔ ∀ i ∈ s, etaleCoordinateValues W v y i ≠ 0 := by
      have hp := localValue_prod (T := openOver ℂ R W) (U := ⊤) s v (p := r)
        (TopologicalSpace.Opens.mem_top _)
      refine (Iff.of_eq (congrArg (· ≠ 0) hp)).trans ?_
      rw [Finset.prod_ne_zero_iff]
      simp only [hval]

end Image

/-! ### Étale coordinates pulled back along `j` -/

section Pullback

variable (j : X ⟶ R)

/-- Functions on a Zariski open `W` of `R` pulled back to `j⁻¹(W)`. -/
def pullbackCoords (W : R.left.Opens) (v : Fin n → Γ(W.toScheme, ⊤)) :
    Fin n → Γ((j.left ⁻¹ᵁ W).toScheme, ⊤) :=
  (j.left ∣_ W).appTop ∘ v

theorem etale_pullbackCoords [IsOpenImmersion j.left] {W : R.left.Opens}
    {v : Fin n → Γ(W.toScheme, ⊤)} (hv : Etale (AffineSpace.homOfVector (W.ι ≫ R.hom) v)) :
    Etale (AffineSpace.homOfVector ((j.left ⁻¹ᵁ W).ι ≫ X.hom) (pullbackCoords j W v)) := by
  have h : (j.left ⁻¹ᵁ W).ι ≫ X.hom = (j.left ∣_ W) ≫ W.ι ≫ R.hom := by
    rw [← Over.w j, morphismRestrict_ι_assoc]
  unfold pullbackCoords
  rw [h, ← AffineSpace.comp_homOfVector]
  infer_instance

theorem etaleCoordinateValues_pullbackCoords {W : R.left.Opens} (v : Fin n → Γ(W.toScheme, ⊤))
    (x : complexPoints X) :
    etaleCoordinateValues (j.left ⁻¹ᵁ W) (pullbackCoords j W v) x =
      etaleCoordinateValues W v ((schemePointTopCatFunctor ℂ ℂ).map j x) := by
  funext i
  obtain ⟨p, rfl⟩ := (rationalPointEquiv ℂ X).surjective x
  change localValue X (j.left ⁻¹ᵁ W)
      ((sectionsCoordEquiv (j.left ⁻¹ᵁ W)).symm (pullbackCoords j W v i))
      ((rationalPointEquiv ℂ X).symm (rationalPointEquiv ℂ X p)) =
    localValue R W ((sectionsCoordEquiv W).symm (v i))
      ((rationalPointEquiv ℂ R).symm (rationalPointEquiv ℂ X p ≫ j))
  rw [← rationalPointEquiv_natural, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    localValue_comp]
  congr 1
  apply (sectionsCoordEquiv (j.left ⁻¹ᵁ W)).injective
  refine ((sectionsCoordEquiv (j.left ⁻¹ᵁ W)).apply_symm_apply _).trans ?_
  set b := (sectionsCoordEquiv W).symm (v i)
  have hb : v i = W.ι.appLE W ⊤ W.ι_preimage_self.ge b :=
    ((sectionsCoordEquiv W).apply_symm_apply (v i)).symm
  calc pullbackCoords j W v i = (j.left ∣_ W).appTop (W.ι.appLE W ⊤ W.ι_preimage_self.ge b) := by
        rw [← hb]; rfl
    _ = ((j.left ⁻¹ᵁ W).ι ≫ j.left).appLE W ⊤ (Scheme.Opens.ι_preimage_self _).ge b :=
        (appTop_appLE_ι (j.left ∣_ W) b _).trans (congrArg (fun φ => φ b)
          (appLE_congr_hom (morphismRestrict_ι j.left W) W ⊤ (Scheme.Opens.ι_preimage_self _).ge))
    _ = (j.left ⁻¹ᵁ W).ι.appLE (j.left ⁻¹ᵁ W) ⊤ _ (j.left.app W b) :=
        (congrArg (fun φ => φ b) (Scheme.Hom.comp_appLE (j.left ⁻¹ᵁ W).ι j.left W ⊤ _)).trans
          (CommRingCat.comp_apply _ _ _)

end Pullback

theorem closedPoint_complexPointMap (j : X ⟶ R) (x : complexPoints X) :
    ((rationalPointEquiv ℂ R).symm ((schemePointTopCatFunctor ℂ ℂ).map j x)).left
        (IsLocalRing.closedPoint ℂ) =
      j.left (((rationalPointEquiv ℂ X).symm x).left (IsLocalRing.closedPoint ℂ)) := by
  obtain ⟨p, rfl⟩ := (rationalPointEquiv ℂ X).surjective x
  change ((rationalPointEquiv ℂ R).symm (rationalPointEquiv ℂ X p ≫ j)).left _ = _
  rw [← rationalPointEquiv_natural, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-! ### Holomorphic functions in étale coordinates -/

section Analytic

variable {Y : Over (Spec (CommRingCat.of ℂ))}

/-- Near a complex point of `W`, a function is complex analytic exactly when it is an analytic
function of étale coordinates on `W` (here shifted by a constant `c`). -/
theorem isComplexAnalyticAt_iff_of_etale {W : Y.left.Opens} {v : Fin n → Γ(W.toScheme, ⊤)}
    (hv : Etale (AffineSpace.homOfVector (W.ι ≫ Y.hom) v)) {y : complexPoints Y}
    (hyW : ((rationalPointEquiv ℂ Y).symm y).left (IsLocalRing.closedPoint ℂ) ∈ W)
    (φ : complexPoints Y → Fin n → ℂ) (c : Fin n → ℂ)
    (hφ : ∀ᶠ y' in 𝓝 y, etaleCoordinateValues W v y' = φ y' + c) (a : complexPoints Y → ℂ) :
    IsComplexAnalyticAt a y ↔
      ∃ G : (Fin n → ℂ) → ℂ, AnalyticAt ℂ G (φ y) ∧ ∀ᶠ y' in 𝓝 y, a y' = G (φ y') := by
  have hφy : etaleCoordinateValues W v y = φ y + c := hφ.self_of_nhds
  constructor
  · rintro ⟨U, hyU, m, b, F, hF, hev⟩
    choose G hG hevG using fun k => exists_analyticAt_complexLocalValue hv (b k) hyU hyW
    refine ⟨fun w => F (fun k => G k (w + c)), ?_, ?_⟩
    · have hin : AnalyticAt ℂ (fun w : Fin n → ℂ => fun k => G k (w + c)) (φ y) := by
        rw [analyticAt_pi_iff]
        intro k
        exact (hG k).comp_of_eq ((analyticAt_id).add analyticAt_const) hφy.symm
      refine hF.comp_of_eq hin (funext fun k => ?_)
      show G k (φ y + c) = _
      rw [← hφy]
      exact ((hevG k).self_of_nhds).symm
    · filter_upwards [hev, hφ, Filter.eventually_all.2 hevG] with y' h1 h2 h3
      rw [h1]
      congr 1
      funext k
      rw [h3 k, h2]
  · rintro ⟨G, hG, ha⟩
    refine ⟨W, hyW, n, fun i => (sectionsCoordEquiv W).symm (v i), fun z => G (z - c), ?_, ?_⟩
    · change AnalyticAt ℂ (fun z => G (z - c)) (etaleCoordinateValues W v y)
      exact hG.comp_of_eq ((analyticAt_id).sub analyticAt_const)
        (by rw [hφy]; exact add_sub_cancel_right _ _)
    · filter_upwards [hφ, ha] with y' h1 h2
      change a y' = G (etaleCoordinateValues W v y' - c)
      rw [h1, add_sub_cancel_right, h2]

end Analytic

/-! ### Charts adapted to the boundary -/

/-- A chart of `R(ℂ)` near a point `r`, adapted to the boundary of `j : X ⟶ R`: an open partial
homeomorphism onto the polydisc of radius `ε` in `ℂⁿ` in which the image of `X(ℂ)` is the
complement of the coordinate hyperplanes `wᵢ = 0`, `i ∈ S`, and in which complex analytic
functions on `R(ℂ)` and on `X(ℂ)` are the analytic functions of the coordinates. -/
structure NormalCrossingsChart (j : X ⟶ R) (r : complexPoints R) where
  /-- The dimension. -/
  n : ℕ
  /-- The boundary coordinates. -/
  S : Finset (Fin n)
  /-- The radius of the polydisc. -/
  ε : ℝ
  ε_pos : 0 < ε
  /-- The chart. -/
  chart : OpenPartialHomeomorph (complexPoints R) (Fin n → ℂ)
  mem_source : r ∈ chart.source
  target_eq : chart.target = Metric.ball 0 ε
  mem_range_iff : ∀ y ∈ chart.source,
    y ∈ range ((schemePointTopCatFunctor ℂ ℂ).map j) ↔ ∀ i ∈ S, chart y i ≠ 0
  isComplexAnalyticAt_iff : ∀ y ∈ chart.source, ∀ a : complexPoints R → ℂ,
    IsComplexAnalyticAt a y ↔
      ∃ G : (Fin n → ℂ) → ℂ, AnalyticAt ℂ G (chart y) ∧ ∀ᶠ y' in 𝓝 y, a y' = G (chart y')
  isComplexAnalyticAt_comp_iff : ∀ x : complexPoints X,
    (schemePointTopCatFunctor ℂ ℂ).map j x ∈ chart.source → ∀ g : complexPoints X → ℂ,
    (IsComplexAnalyticAt g x ↔ ∃ G : (Fin n → ℂ) → ℂ,
      AnalyticAt ℂ G (chart ((schemePointTopCatFunctor ℂ ℂ).map j x)) ∧
        ∀ᶠ x' in 𝓝 x, g x' = G (chart ((schemePointTopCatFunctor ℂ ℂ).map j x')))

/-- Every point of `R(ℂ)` has a chart adapted to a strict normal crossings boundary. -/
theorem nonempty_normalCrossingsChart {j : X ⟶ R} (hj : IsStrictNormalCrossingsComplement j)
    (r : complexPoints R) : Nonempty (NormalCrossingsChart j r) := by
  obtain ⟨_, hloc⟩ := hj
  obtain ⟨W, hrW, n, v, s, hv, hW⟩ :=
    hloc (((rationalPointEquiv ℂ R).symm r).left (IsLocalRing.closedPoint ℂ))
  obtain ⟨e₀, hr, he₀⟩ := exists_openPartialHomeomorph_etaleCoordinateValues hv hrW
  set ψ := etaleCoordinateValues W v with hψ
  set z₀ := ψ r with hz₀
  have he₀r : e₀ r = z₀ := (he₀ r hr).2
  let S' := s.filter fun i => z₀ i ≠ 0
  have hNonzero :
      {z : Fin n → ℂ | ∀ i ∈ S', z i ≠ 0} = ⋂ i ∈ S', {z : Fin n → ℂ | z i ≠ 0} := by
    ext z
    simp
  have hO : IsOpen (e₀.target ∩ {z : Fin n → ℂ | ∀ i ∈ S', z i ≠ 0}) :=
    hNonzero ▸ e₀.open_target.inter (isOpen_biInter_finset fun i _ =>
      isOpen_ne_fun (continuous_apply i) continuous_const)
  have hz₀O : z₀ ∈ e₀.target ∩ {z : Fin n → ℂ | ∀ i ∈ S', z i ≠ 0} :=
    ⟨he₀r ▸ e₀.map_source hr, fun i hi => (Finset.mem_filter.1 hi).2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO z₀ hz₀O
  let e₁ := e₀.trans (Homeomorph.addRight (-z₀)).toOpenPartialHomeomorph
  let e := e₁.trans (OpenPartialHomeomorph.ofSet (Metric.ball 0 ε) Metric.isOpen_ball)
  have he_apply (y : complexPoints R) : e y = e₀ y - z₀ := (sub_eq_add_neg _ _).symm
  have hsrc (y : complexPoints R) : y ∈ e.source ↔ y ∈ e₀.source ∧ e₀ y - z₀ ∈ Metric.ball 0 ε := by
    simp [e, e₁, sub_eq_add_neg]
  have hψe {y : complexPoints R} (hy : y ∈ e.source) : ψ y = e y + z₀ := by
    rw [he_apply, sub_add_cancel]
    exact ((he₀ y ((hsrc y).1 hy).1).2).symm
  have hyW {y : complexPoints R} (hy : y ∈ e.source) :
      ((rationalPointEquiv ℂ R).symm y).left (IsLocalRing.closedPoint ℂ) ∈ W :=
    (he₀ y ((hsrc y).1 hy).1).1
  refine ⟨{
    n := n
    S := s.filter fun i => z₀ i = 0
    ε := ε
    ε_pos := hε
    chart := e
    mem_source := (hsrc r).2 ⟨hr, by rw [he₀r, sub_self]; exact Metric.mem_ball_self hε⟩
    target_eq := ?_
    mem_range_iff := ?_
    isComplexAnalyticAt_iff := ?_
    isComplexAnalyticAt_comp_iff := ?_ }⟩
  · ext w
    simp only [e, e₁, mfld_simps]
    constructor
    · exact fun h => h.1
    · intro hw
      refine ⟨hw, (hball ?_).1⟩
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖w - (-z₀) - z₀‖ < ε
      simpa using hw
  · intro y hy
    rw [mem_range_iff_etaleCoordinateValues_ne_zero j hW (hyW hy)]
    have hyb : ψ y ∈ Metric.ball z₀ ε := by
      rw [Metric.mem_ball, dist_eq_norm, hψe hy, add_sub_cancel_right]
      have := ((hsrc y).1 hy).2
      rwa [← he_apply, Metric.mem_ball, dist_zero_right] at this
    have hS' := (hball hyb).2
    have hzero (i : Fin n) (hi : z₀ i = 0) : ψ y i = e y i := by
      simpa [hi] using congrFun (hψe hy) i
    constructor
    · intro h i hi
      rw [← hzero i (Finset.mem_filter.1 hi).2]
      exact h i (Finset.mem_filter.1 hi).1
    · intro h i hi
      by_cases hz : z₀ i = 0
      · change ψ y i ≠ 0
        rw [hzero i hz]
        exact h i (Finset.mem_filter.2 ⟨hi, hz⟩)
      · exact hS' i (Finset.mem_filter.2 ⟨hi, hz⟩)
  · intro y hy a
    exact isComplexAnalyticAt_iff_of_etale hv (hyW hy) e z₀
      (by
        filter_upwards [e.open_source.mem_nhds hy] with y' hy'
        exact hψe hy') a
  · intro x hx g
    have hxW : ((rationalPointEquiv ℂ X).symm x).left (IsLocalRing.closedPoint ℂ) ∈
        j.left ⁻¹ᵁ W := by
      have h1 := hyW hx
      rw [closedPoint_complexPointMap] at h1
      exact h1
    refine isComplexAnalyticAt_iff_of_etale (etale_pullbackCoords j hv) hxW
      (fun x' => e ((schemePointTopCatFunctor ℂ ℂ).map j x')) z₀ ?_ g
    filter_upwards [((schemePointTopCatFunctor ℂ ℂ).map j).hom.continuous.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hx)] with x' hx'
    rw [etaleCoordinateValues_pullbackCoords]
    exact hψe hx'

end Langlands.Cohomology.ArtinComparison
