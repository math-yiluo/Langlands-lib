import Langlands.Stabilization.Local.WeightedPadic.KernelAsymptotics
import Langlands.Stabilization.Local.WeightedPadic.EllipticKernelProof
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.NestedQuotientFiberBound
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.Representation.Plancherel.RationalTwistStabilizer
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SchwartzCharacterSymmetry
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.EllipticTransition
import Langlands.Endoscopy.Weighted.UniformOuterSupportProof
import Langlands.GroupScheme.Rational.ReductiveParabolicContraction
import Langlands.BruhatTits.Unipotent.CocharacterContraction

/-! # From spectral asymptotics to the compact elliptic kernel -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

namespace KernelSpectrum
section Differences
variable {Λ : Type} [AddCommGroup Λ] {p r : Λ → ℂ} {t v : Λ} {a : ℂ}

private def Decays (v : Λ) (p : Λ → ℂ) : Prop :=
  ∀ x : Λ, Tendsto (fun n : ℕ => p (x + n • v)) atTop (𝓝 0)

private lemma decays_diff (h : Decays v p) (t : Λ) (a : ℂ) : Decays v (diff t a p) := by
  intro x
  simp only [diff, add_right_comm x (_ • v) t]
  simpa using (h (x + t)).sub ((h x).const_mul a)

private lemma diff_comm (t s : Λ) (a b : ℂ) : Function.Commute (diff t a) (diff s b) := by
  intro f
  ext x
  simp only [diff, add_right_comm x t s]
  ring

private lemma diff_zero (t : Λ) (a : ℂ) : diff t a 0 = 0 := by ext; simp [diff]

private lemma poly_diff (hp : PolynomialPart p) (t : Λ) (a : ℂ) :
    PolynomialPart (diff t a p) := by
  intro s
  obtain ⟨n, hn⟩ := hp s
  exact ⟨n, by rw [← (diff_comm t s a 1).iterate_right n p, hn, diff_zero]⟩

private lemma zero_of_poly_decay {n : ℕ} (hp : (diff v 1)^[n] p = 0) (hd : Decays v p) :
    p = 0 := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hp
    have he := ih hp (decays_diff hd v 1)
    have hstep (x : Λ) : p (x + v) = p x := by
      simpa [diff, sub_eq_zero] using congrFun he x
    ext x
    have hseq (k : ℕ) : p (x + k • v) = p x := by
      induction k with
      | zero => simp
      | succ k hk => rw [succ_nsmul, ← add_assoc, hstep, hk]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall
      (fun k => (hseq k).symm))) (hd x)

private lemma zero_of_poly_eigen {n : ℕ} (hp : (diff t 1)^[n] p = 0)
    (he : diff t a p = 0) (ha : a ≠ 1) : p = 0 := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hp
    have hu := ih hp (by rw [diff_comm t t a 1 p, he, diff_zero])
    ext x
    have hf : p (x + t) = p x := by simpa [diff, sub_eq_zero] using congrFun hu x
    have hx : (1 - a) * p x = 0 := by
      simpa [diff, hf, sub_mul] using congrFun he x
    exact (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr ha.symm)

private lemma zero_of_decay_add (hp : PolynomialPart p) (hd : Decays v (p + r))
    {l : List (Λ × {a : ℂ // a ≠ 1})} (hl : eliminate l r = 0) : p = 0 := by
  induction l generalizing p r with
  | nil =>
    change r = 0 at hl
    rw [hl, add_zero] at hd
    exact zero_of_poly_decay (hp v).choose_spec hd
  | cons b l ih =>
    change eliminate l (diff b.1 b.2.val r) = 0 at hl
    have he := decays_diff hd b.1 b.2.val
    rw [show diff b.1 b.2.val (p + r) = diff b.1 b.2.val p + diff b.1 b.2.val r by
      ext; simp only [diff, Pi.add_apply]; ring] at he
    exact zero_of_poly_eigen (hp b.1).choose_spec (ih (poly_diff hp _ _) he hl) b.2.property

private lemma sub_const_poly (hp : PolynomialPart p) (C : ℂ) :
    PolynomialPart (fun x => p x - C) := by
  intro t
  obtain ⟨n, hn⟩ := poly_diff hp t 1 t
  refine ⟨n+1, ?_⟩
  rw [Function.iterate_succ_apply, show diff t 1 (fun x => p x - C) = diff t 1 p by
    ext; simp [diff]]
  exact hn

theorem HasSpectralLimit.eq_of_eventually {J : ℕ → Λ → ℂ} {z C : ℂ}
    (h : HasSpectralLimit v J z)
    (hc : ∀ k x, ∀ᶠ n : ℕ in atTop, J k (x + n • v) = C) : z = C := by
  obtain ⟨c, hlim, hs⟩ := h
  have he (k : ℕ) : c k = C := by
    obtain ⟨p, r, hp, hpc, ⟨l, hl⟩, hd⟩ := hs k
    have hdec : Decays v ((fun x => p x - C) + r) := by
      intro x
      apply (show Tendsto _ atTop (𝓝 (0 : ℂ)) from by simpa only [neg_zero] using (hd x).neg).congr'
      filter_upwards [hc k x] with n hn
      simp only [Pi.add_apply, hn]
      ring
    rw [← hpc]
    exact sub_eq_zero.mp (congrFun (zero_of_decay_add (sub_const_poly hp C) hdec hl) 0)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
    (Eventually.of_forall (fun k => (he k).symm)))

end Differences

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X N : SourceSpace F}

section Descent
open GroupScheme.Dynamic BruhatTits.DynamicUnipotentContainment

omit [CharZero F] in
private lemma conj_cancel (g z : rationalPoints X.G) :
    (rationalTwist X.α).conj g⁻¹ ((rationalTwist X.α).conj g z) = z := by
  rw [← TwistedSpace.conj_mul, mul_inv_cancel, TwistedSpace.conj, inv_one,
    TwistedSpace.one_left, TwistedSpace.right_one]

omit [CharZero F] in
private lemma point_fixed (P : LeviCoordinates X.α N.α) (y : rationalPoints N.G)
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ X.G} (hχ : P.Defines χ) (t : Fˣ) (n : ℕ) :
    cocharPoint χ t ^ n * P.chart.j y =
      P.chart.j y * rationalPoints.mapEquiv X.α (cocharPoint χ t ^ n) := by
  have hm := (P.mem_chart_iff hχ _).mp ⟨y, rfl⟩
  have h : rationalPoints.mapEquiv (adjointAt X.α (P.chart.j y)) (cocharPoint χ t) =
      cocharPoint χ t := by
    change cocharPoint χ t ≫ (adjointAt X.α (P.chart.j y)).hom.hom.hom = _
    rw [cocharPoint_eq, Category.assoc, ← Grp.comp_hom_hom, hm]
  have hpow := congrArg (fun g => g ^ n) h
  rw [← map_pow, Weighted.Unramified.mapEquiv_adjointAt_apply] at hpow
  exact (mul_inv_eq_iff_eq_mul.mp hpow).symm

private lemma not_mem_locus (P : LeviCoordinates X.α N.α) (hp : P.IsProper)
    (y : rationalPoints N.G) (u : P.chart.U) (k : rationalPoints X.G) :
    (rationalTwist X.α).conj k ((rationalTwist X.α).right (P.chart.j y) u.val) ∉ locus X := by
  let z := (rationalTwist X.α).conj k ((rationalTwist X.α).right (P.chart.j y) u.val)
  rintro ⟨⟨R⟩, he⟩
  have hc := isClosed_range_conj_of_geometricClass X.α z
    (geometricClassClosed_of_twistedClassZariskiClosed twistedClassZariskiClosed
      X.G X.D.reductive X.α X.D.finiteOrder z R.semisimple)
    (fun w => rationalClassOpen X.G X.D.reductive X.α w)
  obtain ⟨ψ, _, hψ, hP⟩ := P.exists_invariantCocharacter
  let χ := ψ ≫ P.levi ≫ P.incl
  have hχ : P.Defines χ := by
    refine ⟨P.leviRepresents ψ hP, ?_⟩
    unfold χ
    rw [Category.assoc, ← P.twist, ← Category.assoc, hψ]
  have h := range_comp_radical_eq_unipotent_of_reductive P.reductive χ P.incl hP
    P.radical P.unipotent.1
  have hu : P.chart.U = unipotentPoints χ := P.range.trans
    (congrArg (fun H : SubgroupFunctor X.G => H.carrier (Over.mk (𝟙 _))) h)
  let w : unipotentPoints χ := ⟨u.val, by rw [← hu]; exact u.property⟩
  obtain ⟨t, ht⟩ := exists_unit_tendsto_pow_zero (F := F)
  have hlim := (tendsto_cocharPoint_pow_conj χ t ht w).comp
    (tendsto_id.prodMk (tendsto_const_nhds (x := w)))
  have hr := ((rationalTwist_isTopological X.α).continuous_right.tendsto
    (P.chart.j y, 1)).comp ((tendsto_const_nhds (x := P.chart.j y)).prodMk_nhds hlim)
  have hmem : P.chart.j y ∈ Set.range (fun g => (rationalTwist X.α).conj g z) := by
    rw [← (rationalTwist X.α).right_one (P.chart.j y)]
    apply hc.mem_of_tendsto hr
    filter_upwards with n
    let g := cocharPoint χ t ^ n
    refine ⟨k⁻¹ * g⁻¹, ?_⟩
    dsimp only [z]
    rw [TwistedSpace.conj_mul, conj_cancel]
    change g⁻¹⁻¹ * (P.chart.j y * rationalPoints.mapEquiv X.α u.val) *
      rationalPoints.mapEquiv X.α g⁻¹ = P.chart.j y * rationalPoints.mapEquiv X.α (g * u.val * g⁻¹)
    rw [inv_inv, ← mul_assoc, point_fixed P y hχ t n, map_mul, map_mul]
    simp only [g, mul_assoc]
  obtain ⟨g, hg⟩ := hmem
  apply P.not_elliptic hp y
  apply EllipticAt.of_conj g⁻¹
  rw [← hg, conj_cancel]
  exact he

private lemma constantTest_zero (P : LeviCoordinates X.α N.α) (hp : P.IsProper)
    {h : SchwartzBruhat (rationalPoints X.G)} (hh : Function.support h ⊆ locus X) :
    P.chart.constantTest X.D.ω X.D.continuous h = 0 := by
  ext y
  rw [ParabolicChart.constantTest_apply, ParabolicChart.constant]
  have hv (u : P.chart.U) (k : rationalPoints X.G) :
      h ((rationalTwist X.α).conj k ((rationalTwist X.α).right (P.chart.j y) u.val)) = 0 := by
    by_contra hn
    exact not_mem_locus P hp y u k (hh hn)
  simp [hv]

private lemma proper_zero {h : SchwartzBruhat (rationalPoints X.G)}
    (hh : Function.support h ⊆ locus X) {b : Distribution (rationalPoints X.G)}
    (hb : b ∈ properTerms X) : b h = 0 := by
  induction hb using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨N, L, hp, c, rfl⟩ := hd
    rw [LinearMap.comp_apply, constantTest_zero L.L hp hh, map_zero]
  | zero => rfl
  | add a b _ _ ha hb => simp [ha, hb]
  | smul a b _ hb => simp [hb]

end Descent

section Truncation
open private Kernel.joint_continuous from
  Langlands.Stabilization.Local.WeightedPadic.EllipticKernelProof

private lemma center_closed {G : Type} [Group G] [TopologicalSpace G]
    [T2Space G] [IsTopologicalGroup G] (B : Endoscopy.TwistedSpace G G) (hB : B.IsTopological) :
    IsClosed (↑(Subgroup.center G ⊓ B.centralizer 1) : Set G) := by
  have hZ : IsClosed (Subgroup.center G : Set G) := by
    change IsClosed (Set.center G)
    rw [← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hc := Endoscopy.SimultaneousTransfer.TwistedSpace.continuous_conj B hB
  have hconj : Continuous fun g : G => B.conj g 1 :=
    hc.comp (continuous_id.prodMk (continuous_const (y := (1 : G))))
  have hfix : IsClosed {g : G | B.conj g 1 = 1} := isClosed_eq hconj continuous_const
  exact hZ.inter hfix

omit [CharZero F] in
open Aubert.General Langlands.AlgebraicGeometry.PointTopology in
private lemma center_measure (X : SourceSpace F) : Nonempty (OrbitMeasure X.D.dg (fixedCenter X)) := by
  have hC : IsClosed (fixedCenter X : Set (rationalPoints X.G)) :=
    center_closed _ (rationalTwist_isTopological X.α)
  let := X.D.reductive.smooth
  let : NonarchimedeanGroup (rationalPoints X.G) := Plancherel.rationalPoints_nonarchimedeanGroup X.G
  have : X.D.dg.IsMulRightInvariant :=
    HarishChandraSchwartz.isMulRightInvariant_of_modularCharacter_eq_one _
      (RationalPointFamily.rationalReductiveUnimodularity F X.G X.D.reductive standardCocharacter)
  have : LocallyCompactSpace (fixedCenter X) := hC.locallyCompactSpace
  have : (Measure.haar (G := fixedCenter X)).IsMulRightInvariant := by
    constructor
    intro g
    have hcomm : (fun x : fixedCenter X => x * g) = (g * ·) :=
      funext fun x => Subtype.ext (Subgroup.mem_center_iff.mp g.property.1 x.val)
    rw [hcomm, map_mul_left_eq_self]
  obtain ⟨ν, hν⟩ := compatibleMeasureExists (fixedCenter X) hC X.D.dg Measure.haar
  exact ⟨{ closed := hC, dh := Measure.haar, ν := ν, compat := hν }⟩

omit [CharZero F] in
private lemma compact_fiber (S : Subgroup (rationalPoints X.G))
    [CompactSpace (LeftQuotient (S.subgroupOf (fixedCenter X)))] :
    IsCompact (leftQuotientMap S '' (fixedCenter X : Set (rationalPoints X.G))) := by
  let H := fixedCenter X
  convert isCompact_range (continuous_relativeLeftQuotientMap S H 1) using 1
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨leftQuotientMap (S.subgroupOf H) ⟨x, hx⟩, by rw [relativeLeftQuotientMap_mk, mul_one]⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨x,rfl⟩ := (leftQuotient_isOpenQuotientMap _).surjective r
    rw [relativeLeftQuotientMap_mk, mul_one]
    exact ⟨_, x.property, rfl⟩

private lemma cutoff_eq (hX : AdmissibleCharacter X) {S : Subgroup (rationalPoints X.G)}
    (le : S ≤ fixedCenter X) (m : OrbitMeasure X.D.dg S)
    (d : OrbitMeasure X.D.dg (fixedCenter X)) {c : ℝ} (hc : 0 < c)
    (hm : m.ν.map (leftQuotientProjection le) = ENNReal.ofReal c • d.ν)
    (κ : ℕ → LeftQuotient S → ℂ)
    (hκ : ∀ C : Set (LeftQuotient (fixedCenter X)), IsCompact C →
      ∀ᶠ n : ℕ in atTop, ∀ q, leftQuotientProjection le q ∈ C → κ n q = 1)
    (h f : SchwartzBruhat (rationalPoints X.G))
    (hf : HasCompactSupport (Function.uncurry (ellipticKernel X h f))) :
    ∀ᶠ n in atTop, truncated X le m h f (κ n) =
      (c : ℂ) * ∫ q, ∫ y, ellipticKernel X h f q y ∂X.D.dg ∂d.ν := by
  let K := Function.uncurry (ellipticKernel X h f)
  let C := Prod.fst '' tsupport K
  let A := fun q => ∫ y, ellipticKernel X h f q y ∂X.D.dg
  have ha : StronglyMeasurable A :=
    (Kernel.joint_continuous X hX h f).stronglyMeasurable.integral_prod_right'
  filter_upwards [hκ C (hf.image continuous_fst)] with n hn
  have he (q : LeftQuotient S) : κ n q * A (leftQuotientProjection le q) =
      A (leftQuotientProjection le q) := by
    by_cases hq : leftQuotientProjection le q ∈ C
    · rw [hn q hq, one_mul]
    have hz (y : rationalPoints X.G) : ellipticKernel X h f (leftQuotientProjection le q) y = 0 := by
      by_contra hne
      exact hq ⟨(_,y), subset_tsupport K hne, rfl⟩
    simp [A, hz]
  change (∫ q, κ n q * A (leftQuotientProjection le q) ∂m.ν) = (c : ℂ) * ∫ q, A q ∂d.ν
  simp_rw [he]
  rw [← integral_map (continuous_leftQuotientProjection le).measurable.aemeasurable
    ha.aestronglyMeasurable, hm, integral_smul_measure, ENNReal.toReal_ofReal hc.le, Complex.real_smul]

end Truncation

private lemma assemble {I : Type} (B : I → Block.{u} X) (s : Finset I)
    (hX : AdmissibleCharacter X) (hi : Induction.{u})
    (h : SchwartzBruhat (rationalPoints X.G)) (hh : Function.support h ⊆ locus X)
    (c : ℂ) : ∃ (J : Type) (_ : MeasurableSpace J) (dm : Measure J) (a : J → ℂ)
        (π : J → TemperedOmega.{u} X), ∀ f : SchwartzBruhat (rationalPoints X.G),
      Integrable (fun i => a i * (π i).trace f) dm ∧
      (∫ i, a i * (π i).trace f ∂dm) = c * ∑ i ∈ s, ∫ t, (B i).pair t h f ∂(B i).dm := by
  choose σ hσ using fun (i : I) (t : (B i).T) =>
    hi (B i).L hX (B i).admissible ((B i).τ t)
  let J := Σ i : s, (B i.val).T
  let : MeasurableSpace J := borel J
  have : BorelSpace J := ⟨rfl⟩
  let inc (i : s) : (B i.val).T → J := @Sigma.mk _ (fun i : s => (B i.val).T) i
  have hinc (i : s) : Measurable (inc i) :=
    (continuous_sigmaMk (σ := fun i : s => (B i.val).T)).measurable
  let dm (i : s) := (B i.val).dm.map (inc i)
  let a (j : J) := c * star ((B j.1.val).weight j.2 h)
  let π (j : J) := σ j.1.val j.2
  refine ⟨J, inferInstance, Measure.sum dm, a, π, ?_⟩
  intro f
  let g (j : J) := a j * (π j).trace f
  have he (i : s) (t : (B i.val).T) : g (inc i t) = c * (B i.val).pair t h f := by
    obtain ⟨b, hb, hb'⟩ := (B i.val).split t f
    dsimp only [g, inc, π, a]
    rw [hb', proper_zero hh hb, star_zero, add_zero, mul_assoc,
      hσ i.val t f ((B i.val).L.L.chart.constantTest X.D.ω X.D.continuous f) (fun _ => rfl)]
  have hcont (i : s) : Continuous (g ∘ inc i) := by
    simp only [Function.comp_def, he]
    exact continuous_const.mul ((B i.val).continuous h f)
  have hgc : Continuous g := continuous_sigma hcont
  have hg : Integrable g (Measure.sum dm) := by
    refine integrable_sum_measure (fun i => ?_) (hasSum_fintype _).summable
    exact (integrable_map_measure hgc.aestronglyMeasurable (hinc i).aemeasurable).mpr
      ((hcont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  refine ⟨hg, ?_⟩
  change (∫ j, g j ∂Measure.sum dm) = _
  rw [integral_sum_measure hg, tsum_fintype, ← Finset.sum_attach s, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold dm
  rw [integral_map (hinc i).aemeasurable hgc.aestronglyMeasurable, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (he i))

end KernelSpectrum
open KernelSpectrum
open private Kernel.measure_comparison from Langlands.Stabilization.Local.WeightedPadic.EllipticKernelProof

/-- Remove the truncation on compact kernels and induce the surviving Levi traces. -/
theorem kernelExpansionReduction : KernelExpansionReduction.{u} := by
  intro hs hi F _ _ _ _ _ X hX
  obtain ⟨S, le, m, hS, Λ, hΛ, v, κ, I, B, hκ, hB⟩ := hs X hX
  obtain ⟨d⟩ := center_measure X
  obtain ⟨c, hc, hm⟩ := Kernel.measure_comparison le m d (compact_fiber (X := X) S)
  refine ⟨d, ?_⟩
  intro h hh
  obtain ⟨s, hs⟩ := hB h
  obtain ⟨J, mJ, dm, a, π, hj⟩ := assemble B s hX hi h hh (c : ℂ)⁻¹
  refine ⟨J, mJ, dm, a, π, ?_⟩
  intro f hf
  refine ⟨(hj f).1, ?_⟩
  have hsum := (hs f).2.eq_of_eventually (fun k x => cutoff_eq hX le m d hc hm
    (fun n => κ k (x + n • v)) (hκ k x) h f hf)
  rw [(hj f).2, hsum, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hc.ne')]

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
