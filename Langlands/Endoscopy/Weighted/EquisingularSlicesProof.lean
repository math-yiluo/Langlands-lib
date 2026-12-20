import Langlands.Endoscopy.Weighted.EquisingularSlices

/-! # A local Levi test from the double cosets meeting the unit: proof -/

noncomputable section
open Filter Topology MeasureTheory Langlands.HarmonicAnalysis Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v s e

/-! ## Conjugation by the compact open subgroup preserves the unit -/

namespace Ordinary

variable {A : Tests.{u,v}} (R : Ordinary A)

/-- Conjugation by an element of `K` maps the hyperspecial coset into itself. -/
theorem conj_mem_coset {k : R.G} (hk : k ∈ R.measure.K) {y : R.X} (hy : y ∈ R.coset) :
    R.space.conj k y ∈ R.coset := by
  obtain ⟨k', hk', rfl⟩ := hy
  have had : R.space.ad R.point k ∈ R.measure.K := by
    have h := Subgroup.mem_map_of_mem (R.space.ad R.point).toMonoidHom hk
    rw [R.normalizes] at h
    exact h
  have hright : R.space.right R.point k = R.space.left (R.space.ad R.point k) R.point :=
    ((R.space.chart R.point).apply_symm_apply _).symm
  refine ⟨k⁻¹ * k' * R.space.ad R.point k,
    R.measure.K.mul_mem (R.measure.K.mul_mem (R.measure.K.inv_mem hk) hk') had, ?_⟩
  change R.space.left (k⁻¹ * k' * R.space.ad R.point k) R.point =
    R.space.right (R.space.left k⁻¹ (R.space.left k' R.point)) k
  rw [← R.space.mul_left, R.space.commute, hright, ← R.space.mul_left]

/-- Conjugation by an element of `K` preserves membership in the hyperspecial coset. -/
theorem conj_mem_coset_iff {k : R.G} (hk : k ∈ R.measure.K) (y : R.X) :
    R.space.conj k y ∈ R.coset ↔ y ∈ R.coset := by
  refine ⟨fun h => ?_, R.conj_mem_coset hk⟩
  have h' := R.conj_mem_coset (R.measure.K.inv_mem hk) h
  rwa [← R.space.conj_mul, mul_inv_cancel, TwistedSpace.conj, inv_one, R.space.one_left,
    R.space.right_one] at h'

/-- The unit test is invariant under conjugation by `K`. -/
theorem indicator_conj {k : R.G} (hk : k ∈ R.measure.K) (y : R.X) :
    R.coset.indicator (fun _ => (1 : ℂ)) (R.space.conj k y) =
      R.coset.indicator (fun _ => (1 : ℂ)) y := by
  by_cases hy : y ∈ R.coset
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((R.conj_mem_coset_iff hk y).2 hy)]
  · rw [Set.indicator_of_notMem hy,
      Set.indicator_of_notMem (mt (R.conj_mem_coset_iff hk y).1 hy)]

end Ordinary

namespace LeviSlices

variable {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}
  {R : Ordinary A} {O : OrbitalSpace A p} (D : LeviSlices.{u,v,s,e} R O)

/-! ## Invariance of the integrand -/

/-- Translating on the left by the Levi and on the right by `K` pulls the
restricted unit back along the inverse Levi action. -/
theorem test_mul_mul (m : D.M) (g : R.G) {k : R.G} (hk : k ∈ R.measure.K) :
    D.test (m.val * g * k) =
      Hecke.TestFunction.pullback (Homeomorph.smul (D.groupEquiv.symm m⁻¹)) (D.test g) := by
  apply Subtype.ext
  funext x
  change D.test (m.val * g * k) x = D.test g (D.groupEquiv.symm m⁻¹ • x)
  rw [D.unit, D.unit, R.space.conj_mul, R.space.conj_mul, R.indicator_conj hk, D.conjugation,
    MulEquiv.apply_symm_apply, Subgroup.coe_inv, inv_inv]

/-- Left invariance under the Levi and right invariance under `K`. -/
theorem integrand_mul_mul (τ : Dist A) (m : D.M) (g : R.G) {k : R.G}
    (hk : k ∈ R.measure.K) : D.integrand τ (m.val * g * k) = D.integrand τ g := by
  have hω : (D.ω (m.val * g * k) : ℂ) = (D.ω m.val : ℂ) * D.ω g := by
    rw [map_mul, map_mul, D.unramified k hk, mul_one, Units.val_mul]
  have hO : (O.ω (D.groupEquiv.symm m⁻¹) : ℂ) = (D.ω m.val : ℂ)⁻¹ := by
    rw [← D.restrict, MulEquiv.apply_symm_apply, Subgroup.coe_inv, map_inv,
      Units.val_inv_eq_inv_val]
  have h0 : (D.ω m.val : ℂ) ≠ 0 := Units.ne_zero _
  unfold integrand
  rw [D.invariant m g k hk, D.test_mul_mul m g hk, O.transforms, map_smul, smul_eq_mul, hω, hO]
  field_simp

/-- The integrand is constant on each double coset `M g K`. -/
theorem integrand_eq_of_eq_mul (τ : Dist A) {g h : R.G}
    (hgh : ∃ m ∈ D.M, ∃ k ∈ R.measure.K, h = m * g * k) :
    D.integrand τ h = D.integrand τ g := by
  obtain ⟨m, hm, k, hk, rfl⟩ := hgh
  exact D.integrand_mul_mul τ ⟨m, hm⟩ g hk

/-- The integrand at the chosen representative of the double coset of `g`. -/
theorem integrand_out_mk (τ : Dist A) (g : R.G) :
    D.integrand τ (DoubleCoset.mk D.M R.measure.K g).out = D.integrand τ g :=
  D.integrand_eq_of_eq_mul τ (DoubleCoset.mk_out_eq_mul D.M R.measure.K g)

/-! ## The images of double cosets in the left quotient -/

/-- The image of the double coset `M g_b K` in `M \ G`. -/
def cell (b : R.Cells D.M) : Set (LeftQuotient D.M) :=
  (fun k => (Quotient.mk _ (b.out * k) : LeftQuotient D.M)) '' (R.measure.K : Set R.G)

theorem coefficient_eq (b : R.Cells D.M) :
    D.coefficient b = (D.ν.real (D.cell b) : ℂ) * (D.ω b.out : ℂ) *
      twistedWeight D.Φ D.a (D.height b.out) := rfl

/-- A coset `M g` lies in the image of the double coset `b` exactly when
the representative of `M g` lies in `b`. -/
theorem mem_cell_iff (b : R.Cells D.M) (z : LeftQuotient D.M) :
    z ∈ D.cell b ↔ DoubleCoset.mk D.M R.measure.K z.out = b := by
  constructor
  · rintro ⟨k, hk, hz⟩
    have h : (b.out * k) * z.out⁻¹ ∈ D.M := by
      rw [← QuotientGroup.rightRel_apply]
      apply Quotient.exact
      rw [Quotient.out_eq]
      exact hz.symm
    calc DoubleCoset.mk D.M R.measure.K z.out = DoubleCoset.mk D.M R.measure.K b.out :=
          DoubleCoset.eq.2 ⟨(b.out * k) * z.out⁻¹, h, k⁻¹, R.measure.K.inv_mem hk, by group⟩
      _ = b := DoubleCoset.out_eq' b
  · intro hb
    obtain ⟨h, hh, k, hk, he⟩ := DoubleCoset.eq.1 (hb.trans (DoubleCoset.out_eq' b).symm)
    refine ⟨k⁻¹, R.measure.K.inv_mem hk, ?_⟩
    rw [← Quotient.out_eq z]
    apply Quotient.sound
    change QuotientGroup.rightRel D.M (b.out * k⁻¹) z.out
    rw [QuotientGroup.rightRel_apply, he]
    convert D.M.inv_mem hh using 1
    group

/-- On the image of the double coset `b`, the integrand takes its value at `g_b`. -/
theorem integrand_out_of_mem_cell (τ : Dist A) {b : R.Cells D.M} {z : LeftQuotient D.M}
    (hz : z ∈ D.cell b) : D.integrand τ z.out = D.integrand τ b.out := by
  have h := D.integrand_out_mk τ z.out
  rw [(D.mem_cell_iff b z).1 hz] at h
  exact h.symm

/-- The image of a double coset is compact, hence closed and Borel. -/
theorem measurableSet_cell (b : R.Cells D.M) : MeasurableSet (D.cell b) := by
  have hc : Continuous (fun k : R.G => (Quotient.mk _ (b.out * k) : LeftQuotient D.M)) :=
    continuous_quotient_mk'.comp (continuous_const_mul b.out)
  exact (R.measure.isCompact.image hc).isClosed.measurableSet

end LeviSlices

/-! ## The three assertions -/

/-- `SliceInvarianceStatement`: the integrand is left `M`- and right `K`-invariant. -/
theorem sliceInvariance : SliceInvarianceStatement.{u,v,s,e} := by
  intro A Y _ p R O D τ m g k hk
  exact D.integrand_mul_mul τ m g hk

/-- `EquisingularTestStatement`: one finite sum of Levi tests on all nearby fibers. -/
theorem equisingularTest : EquisingularTestStatement.{u,v,s,e} := by
  intro A Y _ _ _ _ p R O D c hc
  classical
  obtain ⟨L, hL, hev⟩ := hc
  -- A finite cover of the compact bound by translates `l K`.
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover
    (fun l : R.G => (fun x => l⁻¹ * x) ⁻¹' (R.measure.K : Set R.G))
    (fun l => R.measure.isOpen.preimage (continuous_const_mul l⁻¹))
    (fun x _ => Set.mem_iUnion.2 ⟨x, by simp [R.measure.K.one_mem]⟩)
  set P : Finset (R.Cells D.M) := t.image (DoubleCoset.mk D.M R.measure.K) with hP
  -- Every conjugator of a point of a bounded fiber into the unit lies in `P`.
  have hmem : ∀ y, (∀ g x, O.π x = y → R.space.conj g (D.incl x) ∈ R.coset →
      ∃ m : D.M, m.val * g ∈ L) →
      ∀ g x, O.π x = y → R.space.conj g (D.incl x) ∈ R.coset →
        DoubleCoset.mk D.M R.measure.K g ∈ P := by
    intro y hy g x hx hg
    obtain ⟨m, hm⟩ := hy g x hx hg
    obtain ⟨l, hl, hlk⟩ := Set.mem_iUnion₂.1 (ht hm)
    have hlk : l⁻¹ * (m.val * g) ∈ R.measure.K := hlk
    exact Finset.mem_image.2 ⟨l, hl, DoubleCoset.eq.2
      ⟨m.val⁻¹, D.M.inv_mem m.2, l⁻¹ * (m.val * g), hlk, by group⟩⟩
  refine ⟨P, ?_⟩
  filter_upwards [hev, hev.eventually_nhds] with y hy hy'
  refine ⟨fun b ⟨x, hx, hb⟩ => ?_, ?_⟩
  · have h := hmem y hy.1 b.out x hx hb
    rwa [DoubleCoset.out_eq'] at h
  -- Tests attached to double cosets outside `P` vanish near `y`.
  have hzero : ∀ τ ∈ geometricAt A (classFilter p y), ∀ g,
      DoubleCoset.mk D.M R.measure.K g ∉ P → τ (O.test (D.test g)) = 0 := by
    intro τ hτ g hg
    refine (Submodule.mem_dualAnnihilator τ).1 hτ _ ?_
    change ∀ᶠ i in comap p (𝓝 y), A.eval i (O.test (D.test g)) = 0
    filter_upwards [hy'.comap p] with i hi
    refine O.fiber i _ fun x hx => ?_
    rw [D.unit, Set.indicator_of_notMem]
    exact fun h => hg (hmem (p i) hi.1 g x hx h)
  -- Reduce to the generators by linearity.
  intro τ hτ
  let φ : Dist A →ₗ[ℂ] ℂ := R.r - Module.Dual.eval ℂ A.Q
    (D.ratio c • ∑ b ∈ P, D.coefficient b • O.test (D.test b.out))
  suffices hgen : D.generators y ⊆ LinearMap.ker φ by
    have h := Submodule.span_le.2 hgen (hy.2.2 hτ)
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, Module.Dual.eval_apply, sub_eq_zero] at h
  rintro σ ⟨hσ, hint, hform⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, Module.Dual.eval_apply,
    sub_eq_zero, hform, hy.2.1, map_smul, map_sum, smul_eq_mul]
  congr 1
  -- The integrand is a finite combination of indicators of disjoint cells.
  have hdec : (fun z : LeftQuotient D.M => D.integrand σ z.out) =
      fun z => ∑ b ∈ P, (D.cell b).indicator (fun _ => D.integrand σ b.out) z := by
    funext z
    by_cases hz : DoubleCoset.mk D.M R.measure.K z.out ∈ P
    · rw [Finset.sum_eq_single_of_mem _ hz]
      · rw [Set.indicator_of_mem ((D.mem_cell_iff _ z).2 rfl), D.integrand_out_mk]
      · intro b _ hb
        exact Set.indicator_of_notMem (fun h => hb ((D.mem_cell_iff b z).1 h).symm) _
    · rw [Finset.sum_eq_zero]
      · unfold LeviSlices.integrand
        rw [hzero σ hσ _ hz, mul_zero]
      · intro b hb
        exact Set.indicator_of_notMem (fun h => hz (((D.mem_cell_iff b z).1 h) ▸ hb)) _
  rw [hdec, integral_finsetSum]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_indicator_const _ (D.measurableSet_cell b), map_smul, smul_eq_mul,
      Complex.real_smul, D.coefficient_eq]
    unfold LeviSlices.integrand
    ring
  · intro b _
    refine (hint.indicator (D.measurableSet_cell b)).congr (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ D.cell b
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, D.integrand_out_of_mem_cell σ hz]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]

/-- A regular evaluation lies in the local dual at its own class. -/
theorem eval_mem_geometricAt {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y]
    (p : A.Index → Y) (i : A.Index) : A.eval i ∈ geometricAt A (classFilter p (p i)) := by
  refine (Submodule.mem_dualAnnihilator _).2 fun f hf => ?_
  have hf' : ∀ᶠ j in comap p (𝓝 (p i)), A.eval j f = 0 := hf
  exact (Filter.eventually_comap.1 hf').self_of_nhds i rfl

/-- `EquisingularDiagonalStatement`: the germ identity and the reduced expansion. -/
theorem equisingularDiagonal : EquisingularDiagonalStatement.{u,v,s,e} := by
  intro A Y _ _ _ _ p R O D c hc g hg
  obtain ⟨P, hP⟩ := equisingularTest A Y p R O D c hc
  have h1 : ∀ᶠ i in classFilter p c, R.r (A.eval i) =
      A.eval i (D.ratio c • ∑ b ∈ P, D.coefficient b • O.test (D.test b.out)) :=
    (hP.comap p).mono fun i hi => hi.2 _ (eval_mem_geometricAt p i)
  have h2 : ∀ i, R.r (g (A.eval i)) =
      g (A.eval i) (D.ratio c • ∑ b ∈ P, D.coefficient b • O.test (D.test b.out)) :=
    fun i => hP.self_of_nhds.2 _ (hg.1 (LinearMap.mem_range_self g _))
  have h : ∀ᶠ i in classFilter p c, R.r (A.eval i) = R.r (g (A.eval i)) := by
    filter_upwards [h1, hg.2 (D.ratio c • ∑ b ∈ P, D.coefficient b • O.test (D.test b.out))]
      with i hi1 hi2
    rw [hi1, h2, hi2]
  refine ⟨h,
    ⟨{ diagonal := g
       Larger := Empty
       target := Empty.elim
       form := fun i => i.elim
       germ := fun i => i.elim }, rfl, ⟨hg, ?_⟩, fun j => j.elim⟩⟩
  filter_upwards [h] with i hi
  simp [hi, LeviGerms.remainder]

/-- MW II.1.2 in the equisingular case: invariance, the finite Levi test and
the diagonal germ. -/
theorem equisingularSlices : EquisingularSlicesStatement.{u,v,s,e} :=
  ⟨sliceInvariance, equisingularTest, equisingularDiagonal⟩

end Langlands.Endoscopy.Weighted.Unramified
