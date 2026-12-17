import Langlands.Endoscopy.Weighted.EquisingularComparison
import Langlands.Endoscopy.Weighted.OrbitalGermProof

/-! # Comparison of the two weighted Shalika expansions: proof -/

noncomputable section
open Filter MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w

/-! ## Linear identities on regular spans -/

section Span

variable {A : Tests.{u,v}} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Two linear maps that agree on the regular generators of `U` agree on their span. -/
theorem eq_of_mem_regularSpan {U : Set A.Index} {φ ψ : Dist A →ₗ[ℂ] M}
    (h : ∀ i ∈ U, φ (A.eval i) = ψ (A.eval i)) {δ : Dist A} (hδ : δ ∈ regularSpan A U) :
    φ δ = ψ δ :=
  LinearMap.eqOn_span (by rintro _ ⟨i, hi, rfl⟩; exact h i hi) hδ

/-- An identity that holds eventually on regular generators holds eventually on
any family that eventually lies in the span of every such neighborhood. -/
theorem eventually_eq_of_mem_regularSpan {ι : Type*} {l : Filter ι} {V : Set ι}
    {L : Filter A.Index} {d : ι → Dist A} {φ ψ : Dist A →ₗ[ℂ] M}
    (h : ∀ᶠ i in L, φ (A.eval i) = ψ (A.eval i))
    (hd : ∀ U ∈ L, ∀ᶠ j in l, j ∈ V → d j ∈ regularSpan A U) :
    ∀ᶠ j in l, j ∈ V → φ (d j) = ψ (d j) :=
  (hd _ h).mono fun _ hj hV => eq_of_mem_regularSpan (fun _ hi => hi) (hj hV)

end Span

/-! ## The central sum -/

namespace Auxiliary

variable {B : Tests.{u,v}} (D : Auxiliary B)

/-- A central coset is open, hence Borel. -/
theorem measurableSet_cell (x : D.C) : MeasurableSet (D.cell x) :=
  ((continuous_const_mul x⁻¹).isOpen_preimage _ D.measure.isOpen).measurableSet

/-- A central coset has volume one. -/
theorem measure_cell (x : D.C) : D.measure.μ (D.cell x) = 1 := by
  have := D.measure.haar
  rw [cell, measure_preimage_mul, D.measure.volume]

/-- The unramified character is constant on a central coset. -/
theorem χ_eq_of_mem_cell {x z : D.C} (hz : z ∈ D.cell x) : D.χ z = D.χ x := by
  have h1 : D.χ (x⁻¹ * z) = 1 := D.unramified _ hz
  calc D.χ z = D.χ (x * (x⁻¹ * z)) := by rw [mul_inv_cancel_left]
    _ = D.χ x := by rw [map_mul, h1, mul_one]

end Auxiliary

/-- The integrand is a finite linear combination of indicators of central
cosets of volume one. -/
theorem centralSum : CentralSumStatement.{u,v} := by
  intro B D P hdisj δ hres
  let a : D.C → ℂ := fun x => (↑(D.χ x) : ℂ)⁻¹ * D.ordinary.r (D.atCenter x δ)
  have hpt : ∀ z, (↑(D.χ z) : ℂ)⁻¹ * D.ordinary.r (D.translate z (D.lift δ)) =
      ∑ x ∈ P, (D.cell x).indicator (fun _ => a x) z := by
    intro z
    by_cases hz : ∃ x ∈ P, z ∈ D.cell x
    · obtain ⟨x, hx, hzx⟩ := hz
      rw [Finset.sum_eq_single_of_mem x hx, Set.indicator_of_mem hzx]
      · change (↑(D.χ z) : ℂ)⁻¹ * D.ordinary.r (D.atCenter z δ) = a x
        rw [D.χ_eq_of_mem_cell hzx, hres.1 x hx z hzx]
      · intro y hy hyx
        apply Set.indicator_of_notMem
        intro hzy
        exact Set.disjoint_left.mp (hdisj hy hx hyx) hzy hzx
    · push Not at hz
      rw [Finset.sum_eq_zero fun x hx => Set.indicator_of_notMem (hz x hx) _]
      change (↑(D.χ z) : ℂ)⁻¹ * D.ordinary.r (D.atCenter z δ) = 0
      rw [hres.2 z hz, mul_zero]
  change ∫ c, (↑(D.χ c) : ℂ)⁻¹ * D.ordinary.r (D.translate c (D.lift δ)) ∂D.measure.μ = _
  rw [show (fun c => (↑(D.χ c) : ℂ)⁻¹ * D.ordinary.r (D.translate c (D.lift δ))) =
    fun z => ∑ x ∈ P, (D.cell x).indicator (fun _ => a x) z from funext hpt]
  rw [integral_finsetSum P fun x _ => (integrable_indicator_iff (D.measurableSet_cell x)).mpr
    (integrableOn_const (by rw [D.measure_cell x]; exact ENNReal.one_ne_top))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_indicator_const _ (D.measurableSet_cell x), measureReal_def, D.measure_cell x,
    ENNReal.toReal_one, one_smul]

/-! ## The stable expansion -/

variable {A B : Tests.{u,v}}

/-- On one auxiliary space, the ordinary expansions on the central translates
add up to the expansion of the average. -/
theorem LiftGerms.eventually_average {D : Auxiliary B} {H : LiftGerms D} {L' : Filter B.Index}
    {V : Set B.Index} {g' : Module.End ℂ (Dist B)} (hH : H.Expands L' V g')
    (hg' : IsGerm B L' g') :
    ∀ᶠ j in L', j ∈ V → D.average (B.eval j) =
      D.average (g' (B.eval j)) + H.remainder (B.eval j) := by
  obtain ⟨hdisj, hgeo, hres, hx⟩ := hH
  have hloc : ∀ x ∈ H.points, ∀ᶠ j in L', j ∈ V →
      D.ordinary.r (D.atCenter x (B.eval j)) =
        D.ordinary.r (D.atCenter x (g' (B.eval j))) +
          (H.terms x).remainder (D.atCenter x (B.eval j)) := by
    intro x hxP
    obtain ⟨hexp, hspan, hcomm⟩ := hx x hxP
    have h1 := eventually_eq_of_mem_regularSpan (V := V) (l := L')
      (d := fun j => D.atCenter x (B.eval j)) (φ := D.ordinary.r)
      (ψ := D.ordinary.r ∘ₗ (H.terms x).diagonal + (H.terms x).remainder) hexp.2 hspan
    filter_upwards [h1, hcomm] with j h1 h2 hV
    rw [← h2 hV]
    exact h1 hV
  filter_upwards [hres, (eventually_all_finset H.points).mpr hloc] with j hres hall hV
  rw [centralSum B D H.points hdisj _ (hres hV),
    centralSum B D H.points hdisj _ (hgeo _ (hg'.1 ⟨B.eval j, rfl⟩)), LiftGerms.remainder,
    LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hall x hx hV, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, mul_add]

/-- If the larger Levi germs vanish near every lifted class, so does the
remainder of the average. -/
theorem LiftGerms.eventually_remainder_eq_zero {D : Auxiliary B} {H : LiftGerms D}
    {L' : Filter B.Index} {V : Set B.Index} {g' : Module.End ℂ (Dist B)}
    (hH : H.Expands L' V g') (hv : ∀ x ∈ H.points, (H.terms x).Vanishes (H.nearClass x)) :
    ∀ᶠ j in L', j ∈ V → H.remainder (B.eval j) = 0 := by
  obtain ⟨-, -, -, hx⟩ := hH
  have hloc : ∀ x ∈ H.points, ∀ᶠ j in L', j ∈ V →
      (H.terms x).remainder (D.atCenter x (B.eval j)) = 0 := by
    intro x hxP
    have hz : ∀ᶠ i in H.nearClass x,
        (H.terms x).remainder (D.aux.eval i) = (0 : Form D.aux) (D.aux.eval i) := by
      filter_upwards [eventually_all.mpr (hv x hxP)] with i hi
      simp [LeviGerms.remainder, LinearMap.sum_apply, hi]
    exact eventually_eq_of_mem_regularSpan (d := fun j => D.atCenter x (B.eval j)) hz
      (hx x hxP).2.1
  filter_upwards [(eventually_all_finset H.points).mpr hloc] with j hall hV
  rw [LiftGerms.remainder, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun x hx => by
    rw [LinearMap.smul_apply, LinearMap.comp_apply, hall x hx hV, smul_zero]

variable {E : Tower.{u,v,w} B}

/-- The stable expansion at a node, by induction on the dimension parameter. -/
theorem LocalComparison.eventually_s {R : Ordinary A} {H : LocalComparison A E}
    {L : Filter A.Index} {L' : Filter B.Index} {V : Set B.Index}
    (hH : H.Expands R L L' V) (n : E.Node) :
    ∀ᶠ j in L', j ∈ V → E.s n (B.eval j) =
      E.s n (H.stable (B.eval j)) + H.stableRemainder n (B.eval j) := by
  have hchild : ∀ i : E.Proper n, ∀ᶠ j in L', j ∈ V → E.s (E.child n i) (B.eval j) =
      E.s (E.child n i) (H.stable (B.eval j)) +
        H.stableRemainder (E.child n i) (B.eval j) :=
    fun i => LocalComparison.eventually_s hH (E.child n i)
  filter_upwards [(H.lifted n).eventually_average (hH.2.2 n) hH.2.1,
    eventually_all.mpr hchild] with j h0 hc hV
  have hc' := fun i => hc i hV
  rw [Tower.s, LocalComparison.stableRemainder]
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, h0 hV, hc',
    smul_add, Finset.sum_add_distrib]
  ring
termination_by E.dim n
decreasing_by exact E.decreases _ _

/-- Vanishing of the stable remainder, by induction on the dimension parameter. -/
theorem LocalComparison.eventually_stableRemainder_eq_zero {R : Ordinary A}
    {H : LocalComparison A E} {L : Filter A.Index} {L' : Filter B.Index} {V : Set B.Index}
    (hH : H.Expands R L L' V) (hv : H.Vanishes L) (n : E.Node) :
    ∀ᶠ j in L', j ∈ V → H.stableRemainder n (B.eval j) = 0 := by
  have hchild : ∀ i : E.Proper n, ∀ᶠ j in L', j ∈ V →
      H.stableRemainder (E.child n i) (B.eval j) = 0 :=
    fun i => LocalComparison.eventually_stableRemainder_eq_zero hH hv (E.child n i)
  filter_upwards [(H.lifted n).eventually_remainder_eq_zero (hH.2.2 n) (hv.2 n),
    eventually_all.mpr hchild] with j h0 hc hV
  have hc' := fun i => hc i hV
  rw [LocalComparison.stableRemainder]
  simp [LinearMap.sum_apply, h0 hV, hc']
termination_by E.dim n
decreasing_by exact E.decreases _ _

/-- MW II.4.5(2) before and after the vanishing of the larger Levi germs. -/
theorem stableExpansion : StableExpansionStatement.{u,v,w} := by
  intro A B R E H L L' V hH n
  refine ⟨H.eventually_s hH n, fun hv => ?_⟩
  filter_upwards [H.eventually_s hH n, H.eventually_stableRemainder_eq_zero hH hv n]
    with j h1 h2 hV
  rw [h1 hV, h2 hV, add_zero]

/-! ## Comparison on a regular lift -/

/-- Subtract the two expansions at a regular lift chosen in the intersection of
the neighborhoods of transfer commutation and of both expansions. -/
theorem regularComparison : RegularComparisonStatement.{u,v,w} := by
  intro A B R E I _ root weight m T hT hreg L L' _ _ hnear hdet H hH τ hτ
  have hord := hH.1
  have hst := hH.2.1
  -- a neighborhood on which transfer commutes with the two germs
  obtain ⟨U₁, hU₁, hcomm⟩ :=
    (transferGerm A B m T hT L L' hnear hdet).2 H.ordinary.diagonal H.stable hord.1 hst
  -- the stable expansion at every root
  have hs : ∀ᶠ j in L', ∀ i, j ∈ m.regular → E.s (root i) (B.eval j) =
      E.s (root i) (H.stable (B.eval j)) + H.stableRemainder (root i) (B.eval j) :=
    eventually_all.mpr fun i => H.eventually_s hH (root i)
  -- the ordinary expansion on the transposed matching rows
  have ho : ∀ᶠ j in L', j ∈ m.regular → T.dualMap (B.eval j) ∈
      LinearMap.eqLocus R.r (R.r ∘ₗ H.ordinary.diagonal + H.ordinary.remainder) :=
    hnear.eventually_mem hT _ hord.2
  have main : ∀ U ∈ L', ∃ δ ∈ regularSpan B (U ∩ m.regular), H.stable δ = τ ∧
      H.ordinary.diagonal (T.dualMap δ) = T.dualMap τ ∧
      E.rE root weight τ - R.transferred T τ =
        H.ordinary.remainder (T.dualMap δ) - H.endoscopicRemainder root weight δ := by
    intro U hU
    obtain ⟨δ, hδ, hgδ⟩ := (regularLift B L').2 H.stable hst m.regular hdet _
      (inter_mem (inter_mem (inter_mem hU hU₁) hs) ho) τ hτ
    -- `δ` is a combination of regular generators in every listed neighborhood
    have hmono : ∀ {S : Set B.Index},
        U ∩ U₁ ∩ {j | ∀ i, j ∈ m.regular → E.s (root i) (B.eval j) =
            E.s (root i) (H.stable (B.eval j)) + H.stableRemainder (root i) (B.eval j)} ∩
          {j | j ∈ m.regular → T.dualMap (B.eval j) ∈
            LinearMap.eqLocus R.r (R.r ∘ₗ H.ordinary.diagonal + H.ordinary.remainder)} ⊆ S →
        δ ∈ regularSpan B (S ∩ m.regular) := fun hS =>
      Submodule.span_mono (Set.image_mono (Set.inter_subset_inter_left _ hS)) hδ
    refine ⟨δ, hmono fun j hj => hj.1.1.1, hgδ, ?_, ?_⟩
    · rw [hcomm δ (hmono fun j hj => hj.1.1.2), hgδ]
    -- the weighted forms agree on the regular lift
    have h1 : E.rE root weight δ = R.transferred T δ :=
      eq_of_mem_regularSpan (fun j hj => hreg ⟨j, hj.2⟩) hδ
    -- the stable expansion at the regular lift
    have h2 : E.rE root weight δ =
        (E.rE root weight ∘ₗ H.stable + H.endoscopicRemainder root weight) δ := by
      refine eq_of_mem_regularSpan (fun j hj => ?_) hδ
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Tower.rE,
        LocalComparison.endoscopicRemainder, LinearMap.sum_apply, LinearMap.smul_apply,
        hj.1.1.2 _ hj.2, smul_add, Finset.sum_add_distrib]
    -- the ordinary expansion at its transpose
    have h3 : (R.r ∘ₗ T.dualMap) δ =
        (R.r ∘ₗ H.ordinary.diagonal ∘ₗ T.dualMap + H.ordinary.remainder ∘ₗ T.dualMap) δ :=
      eq_of_mem_regularSpan (fun j hj => hj.1.2 hj.2) hδ
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hgδ,
      hcomm δ (hmono fun j hj => hj.1.1.2)] at h2 h3
    simp only [Ordinary.transferred, LinearMap.comp_apply] at h1 ⊢
    linear_combination h1 - h2 + h3
  refine ⟨main, fun hv => ?_⟩
  -- vanishing of the ordinary remainder on the transposed rows
  have hP : ∀ᶠ j in L', j ∈ m.regular →
      T.dualMap (B.eval j) ∈ LinearMap.ker H.ordinary.remainder := by
    refine hnear.eventually_mem hT _ ?_
    filter_upwards [eventually_all.mpr hv.1] with i hi
    simp [LeviGerms.remainder, LinearMap.sum_apply, hi]
  -- vanishing of the endoscopic remainder
  have hPE : ∀ᶠ j in L', j ∈ m.regular → H.endoscopicRemainder root weight (B.eval j) = 0 := by
    filter_upwards [eventually_all.mpr fun i =>
      H.eventually_stableRemainder_eq_zero hH hv (root i)] with j hj hreg'
    simp [LocalComparison.endoscopicRemainder, LinearMap.sum_apply, fun i => hj i hreg']
  obtain ⟨δ, hδ, -, -, hcmp⟩ := main _ (inter_mem hP hPE)
  have h1 : (H.ordinary.remainder ∘ₗ T.dualMap) δ = (0 : Form B) δ :=
    eq_of_mem_regularSpan (fun j hj => hj.1.1 hj.2) hδ
  have h2 : H.endoscopicRemainder root weight δ = (0 : Form B) δ :=
    eq_of_mem_regularSpan (fun j hj => hj.1.2 hj.2) hδ
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at h1
  rw [LinearMap.zero_apply] at h2
  rw [h1, h2, sub_zero] at hcmp
  exact sub_eq_zero.mp hcmp

/-- MW II.4.5: the central sum, the stable expansion and the comparison on
arbitrarily close regular lifts. -/
theorem equisingularComparison : EquisingularComparisonStatement.{u,v,w} :=
  ⟨centralSum, stableExpansion, regularComparison⟩

end Langlands.Endoscopy.Weighted.Unramified
