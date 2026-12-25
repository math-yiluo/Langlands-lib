import Langlands.Endoscopy.Weighted.DensityComponents
import Langlands.Endoscopy.Weighted.DensityPieceProof
import Langlands.Analysis.Local.QuotientOrbitalInStages
import Langlands.Global.OrbitSection

/-! # Finite stabilizer fibers for unipotent densities: proof -/

noncomputable section
open Filter Topology MeasureTheory Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj ProbabilityTheory

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

universe t m e u v

attribute [local instance] radicalTop radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- The relative quotient map at `g` sends a class to the class of its chosen
representative times `g`. -/
theorem relativeLeftQuotientMap_eq_out {M : Type u} [Group M] (A H : Subgroup M) (g : M)
    (i : LeftQuotient (A.subgroupOf H)) :
    relativeLeftQuotientMap A H g i = leftQuotientMap A (i.out.val * g) := by
  conv_lhs => rw [← Quotient.out_eq i]
  rfl

/-- Integration in stages against counting measure on the finite intermediate
quotient, applied to indicators. -/
theorem componentSum : ComponentSumStatement.{u,v} := by
  intro M _ _ _ _ _ _ _ _ A H le dg _ m n c X _ ρ f hf hρ
  have : Finite (LeftQuotient (A.subgroupOf H)) := c.finite
  have : LocallyCompactSpace H := n.closed.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set M)
  have : SigmaCompactSpace H := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SFinite n.dh := inferInstance
  obtain ⟨ρ₀, -, hρ₀, -⟩ := exists_continuous_isNormalizingFunction A m.closed m.dh
  let κ := quotientInStagesKernel (Z := A) (μH := n.dh) n.closed ρ₀
  have hcomp : κ ∘ₘ n.ν = m.ν :=
    m.compat.quotientInStagesKernel_comp m.closed n.closed n.compat hρ₀
  have hmk : ∀ g, κ (leftQuotientMap H g) =
      (Measure.count : Measure (LeftQuotient (A.subgroupOf H))).map
        (relativeLeftQuotientMap A H g) :=
    fun g => c.count.quotientInStagesKernel_mk m.closed n.closed le c.transport.map_eq hρ₀ g
  have hπA : Measurable (leftQuotientMap A) := continuous_quotient_mk'.measurable
  have hmeas : ∀ i : LeftQuotient (A.subgroupOf H),
      Measurable (fun x => leftQuotientMap A (i.out.val * f x)) :=
    fun i => hπA.comp (hf.const_mul _)
  ext s hs
  have hpt : ∀ x, κ (leftQuotientMap H (f x)) s =
      ∑' i : LeftQuotient (A.subgroupOf H),
        ((fun x => leftQuotientMap A (i.out.val * f x)) ⁻¹' s).indicator 1 x := by
    intro x
    have hr := (continuous_relativeLeftQuotientMap A H (f x)).measurable hs
    rw [hmk, Measure.map_apply (continuous_relativeLeftQuotientMap A H _).measurable hs,
      Measure.count, Measure.sum_apply _ hr]
    refine tsum_congr fun i => ?_
    rw [Measure.dirac_apply' _ hr]
    by_cases h : leftQuotientMap A (i.out.val * f x) ∈ s
    · rw [Set.indicator_of_mem (by rwa [Set.mem_preimage, relativeLeftQuotientMap_eq_out]),
        Set.indicator_of_mem (by exact h)]
      rfl
    · rw [Set.indicator_of_notMem (by rwa [Set.mem_preimage, relativeLeftQuotientMap_eq_out]),
        Set.indicator_of_notMem (by exact h)]
  rw [← hcomp, Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable _), ← hρ.map_eq,
    lintegral_map (ProbabilityTheory.Kernel.measurable_coe κ hs) hρ.measurable,
    Measure.sum_apply _ hs]
  calc ∫⁻ x, κ (leftQuotientMap H (f x)) s ∂ρ
      = ∫⁻ x, ∑' i : LeftQuotient (A.subgroupOf H),
          ((fun x => leftQuotientMap A (i.out.val * f x)) ⁻¹' s).indicator 1 x ∂ρ :=
        lintegral_congr hpt
    _ = ∑' i : LeftQuotient (A.subgroupOf H),
          ∫⁻ x, ((fun x => leftQuotientMap A (i.out.val * f x)) ⁻¹' s).indicator 1 x ∂ρ :=
        lintegral_tsum fun i => (measurable_one.indicator (hmeas i hs)).aemeasurable
    _ = _ := by
        refine tsum_congr fun i => ?_
        rw [lintegral_indicator_one (hmeas i hs), Measure.map_apply (hmeas i) hs]

/-- Equality of right cosets is preserved by right multiplication. -/
theorem leftQuotientMap_mul_of_eq {M : Type u} [Group M] {H : Subgroup M} {a b : M}
    (h : leftQuotientMap H a = leftQuotientMap H b) (g : M) :
    leftQuotientMap H (a * g) = leftQuotientMap H (b * g) := by
  have hb : b * a⁻¹ ∈ H := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  rwa [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

namespace MovingOrbit

variable {I : Type} {F : Type t} [Field F] {M : Type u} [Group M]
  {X : Type v} {B : TwistedSpace M X} {H : Subgroup M} (P : MovingOrbit F I B H)

/-- Left multiplication by `H` does not change the conjugate of a moving point. -/
theorem conj_mul_left {h : M} (hh : h ∈ H) (b : Torus F I) (g : M) :
    B.conj (h * g) (P.p b) = B.conj g (P.p b) := by
  rw [B.conj_mul, show B.conj h (P.p b) = P.p b from P.hp b hh]

/-- Left multiplication by `H` does not change the character. -/
theorem ω_mul_left {h : M} (hh : h ∈ H) (g : M) : P.ω (h * g) = P.ω g := by
  rw [map_mul, show P.ω h = 1 from P.hω ⟨h, hh⟩, one_mul]

/-- Left multiplication by `H` does not change the weight. -/
theorem v_mul_left {h : M} (hh : h ∈ H) (b : Torus F I) (g : M) : P.v b (h * g) = P.v b g :=
  P.hv b ⟨h, hh⟩ g

end MovingOrbit

namespace DensityData

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}
  {M : Type u} [Group M] [TopologicalSpace M] {X : Type v}
  {B : TwistedSpace M X} {A H : Subgroup M} {P : MovingOrbit F I B H}
  {D : DensityData.{t,m} R} {σ : Measure (LeftQuotient H)}

/-- With `j` and `k` continuous, the map `x ↦ H r(x)` has a measurable lift to
the group, and the product map built from it is measurable. -/
theorem Presentation.exists_lift [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (hH : IsClosed (H : Set M))
    (T : D.Presentation P σ) (hj : Continuous T.j) (hk : Continuous T.k) :
    ∃ r₀ : D.X → M, (∀ x, leftQuotientMap H (r₀ x) = leftQuotientMap H (T.r x)) ∧
      Measurable (fun z : D.Y × D.X × RationalPoint.unipotent R.χ =>
        r₀ z.2.1 * T.j z.2.2.val * T.k z.1) := by
  have : BorelSpace (rationalPoints R.G) := ⟨rfl⟩
  have hjm : Measurable (fun n : RationalPoint.unipotent R.χ => T.j n.val) :=
    (hj.comp continuous_subtype_val).measurable
  have hkm : Measurable T.k := hk.measurable
  by_cases hY : Nonempty D.Y
  · obtain ⟨y₀⟩ := hY
    have : T2Space (LeftQuotient H) := leftQuotient_t2Space H hH
    obtain ⟨c, hc, hcs⟩ :=
      Langlands.Global.WeilSiegel.exists_measurable_orbit_section (leftQuotientMap H)
        (leftQuotient_isOpenQuotientMap H).continuous
    have hφ : Measurable (fun x => leftQuotientMap H (T.r x)) := by
      have h1 : Measurable (fun x : D.X =>
          ((y₀, x, (1 : RationalPoint.unipotent R.χ)) : D.Y × D.X × RationalPoint.unipotent R.χ)) :=
        measurable_const.prodMk (measurable_id.prodMk measurable_const)
      have h2 := (rightTranslate H (T.k y₀)⁻¹).continuous.measurable.comp
        (T.measure.measurable.comp h1)
      convert h2 using 1
      funext x
      simp [Function.comp_def, rightTranslate_mk]
    refine ⟨fun x => c (leftQuotientMap H (T.r x)), fun x => hcs _ ⟨_, rfl⟩, ?_⟩
    exact (((hc.comp hφ).comp (measurable_fst.comp measurable_snd)).mul
      (hjm.comp (measurable_snd.comp measurable_snd))).mul (hkm.comp measurable_fst)
  · have : IsEmpty D.Y := not_nonempty_iff.mp hY
    exact ⟨T.r, fun _ => rfl, Subsingleton.measurable⟩

/-- Replacing `r(x)` by `h(x) r(x)` with `h(x) ∈ H` gives a presentation of the
corresponding measure for the restricted moving orbit, with the same heights. -/
theorem Presentation.exists_translate (T : D.Presentation P σ) (le : A ≤ H) (r' : D.X → M)
    (hr' : ∀ x, ∃ h ∈ H, r' x = h * T.r x) {τ : Measure (LeftQuotient A)}
    (hτ : MeasurePreserving (fun z : D.Y × D.X × RationalPoint.unipotent R.χ =>
      leftQuotientMap A (r' z.2.1 * T.j z.2.2.val * T.k z.1)) (D.dy.prod (D.ν.prod D.du)) τ)
    {d : ℕ} {Q : D.Coordinates} {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ : Finset E} {a : Submodule ℝ E} {L : (Q.chart d).LeviData Φ a}
    (V : OrbitChart.ExtremalData L) (w : V.Λ → Torus F I → (D.idx → F) → V.κ → F)
    (hT : T.Heights V w) :
    ∃ U : D.Presentation (P.restrict le) τ, U.Heights V w := by
  let U : D.Presentation (P.restrict le) τ :=
    { j := T.j, i := T.i, r := r', k := T.k, c := T.c, measure := hτ,
      intertwine := T.intertwine, trivial := T.trivial,
      conjugate := by
        filter_upwards [T.conjugate] with b hb
        refine ⟨hb.1, ?_⟩
        filter_upwards [hb.2] with x hx
        obtain ⟨h, hh, hrx⟩ := hr' x
        refine ⟨?_, fun y g => ?_⟩
        · change B.conj (r' x) (P.p b) = _
          rw [hrx, P.conj_mul_left hh]
          exact hx.1
        · change _ = P.f _ * (P.ω (r' x * T.k y) : ℂ)
          rw [hrx, mul_assoc h, P.ω_mul_left hh]
          exact hx.2 y g }
  refine ⟨U, ?_⟩
  obtain ⟨h, h1, h2, h3, h4⟩ := hT
  refine ⟨h, h1, h2, h3, ?_⟩
  filter_upwards [h4] with b hb
  refine ⟨?_, hb.2⟩
  filter_upwards [hb.1] with x hx
  obtain ⟨g, hg, hrx⟩ := hr' x
  filter_upwards [hx] with n hn
  refine ⟨hn.1, ?_, fun y => ?_⟩
  · change P.v b (r' x * T.j n.val) = P.v b (T.j n.val)
    rw [hrx, mul_assoc g, P.v_mul_left hg]
    exact hn.2.1
  · change P.v b (r' x * T.j n.val * T.k y) = P.v b (r' x * T.j n.val)
    rw [hrx, mul_assoc g, mul_assoc g, P.v_mul_left hg, P.v_mul_left hg]
    exact hn.2.2 y

end DensityData

/-- A piece for each intermediate coset, through the counting formula. -/
theorem densityCover : DensityCoverStatement.{t,m,e,u,v} := by
  intro I _ F _ _ _ _ _ S R M _ _ _ _ _ _ _ _ X B A H P le dg _ m n c D T hj hk d Q E _ _ _
    Φ a hΦ ha L V w hH hD hBd
  have : Finite (LeftQuotient (A.subgroupOf H)) := c.finite
  obtain ⟨r₀, hr₀, hf⟩ := T.exists_lift n.closed hj hk
  let ρ := D.dy.prod (D.ν.prod D.du)
  let f := fun z : D.Y × D.X × RationalPoint.unipotent R.χ => r₀ z.2.1 * T.j z.2.2.val * T.k z.1
  have hq : MeasurePreserving (fun z => leftQuotientMap H (f z)) ρ n.ν := by
    have he : (fun z => leftQuotientMap H (f z)) =
        fun z : D.Y × D.X × RationalPoint.unipotent R.χ =>
          leftQuotientMap H (T.r z.2.1 * T.j z.2.2.val * T.k z.1) := by
      funext z
      simp only [f, mul_assoc]
      exact leftQuotientMap_mul_of_eq (hr₀ z.2.1) _
    rw [he]
    exact T.measure
  have hsum := componentSum.{u, max t m} le m n c ρ f hf hq
  have hpiece : ∀ i : LeftQuotient (A.subgroupOf H), (P.restrict le).Piece.{t,m,e,u,v} S
      (ρ.map (fun z => leftQuotientMap A (i.out.val * f z))) := by
    intro i
    have hr' : ∀ x, ∃ h ∈ H, i.out.val * r₀ x = h * T.r x := by
      intro x
      have hx : T.r x * (r₀ x)⁻¹ ∈ H := QuotientGroup.rightRel_apply.mp (Quotient.exact (hr₀ x))
      refine ⟨i.out.val * (T.r x * (r₀ x)⁻¹)⁻¹, H.mul_mem i.out.property (H.inv_mem hx), ?_⟩
      group
    have hm : Measurable (fun z => leftQuotientMap A (i.out.val * f z)) :=
      continuous_quotient_mk'.measurable.comp (hf.const_mul _)
    have he : (fun z : D.Y × D.X × RationalPoint.unipotent R.χ =>
        leftQuotientMap A (i.out.val * r₀ z.2.1 * T.j z.2.2.val * T.k z.1)) =
        fun z => leftQuotientMap A (i.out.val * f z) := by
      funext z
      simp only [f, mul_assoc]
    have hτ : MeasurePreserving (fun z : D.Y × D.X × RationalPoint.unipotent R.χ =>
        leftQuotientMap A (i.out.val * r₀ z.2.1 * T.j z.2.2.val * T.k z.1)) ρ
        (ρ.map (fun z => leftQuotientMap A (i.out.val * f z))) := by
      rw [he]
      exact hm.measurePreserving ρ
    obtain ⟨U, hU⟩ := T.exists_translate le (fun x => i.out.val * r₀ x) hr' hτ V w hH
    exact densityPresentation U hΦ ha V w hU hD hBd
  have : Fintype (LeftQuotient (A.subgroupOf H)) := Fintype.ofFinite _
  let e := Finite.equivFin (LeftQuotient (A.subgroupOf H))
  refine ⟨Nat.card (LeftQuotient (A.subgroupOf H)),
    fun k => ρ.map (fun z => leftQuotientMap A ((e.symm k).out.val * f z)), ?_,
    fun k => hpiece _⟩
  rw [hsum, Measure.sum_fintype]
  exact (Equiv.sum_comp e.symm (fun i : LeftQuotient (A.subgroupOf H) =>
    ρ.map (fun z => leftQuotientMap A (i.out.val * f z)))).symm

/-- Both parts of `DensityComponentsStatement`. -/
theorem densityComponents : DensityComponentsStatement.{t,m,e,u,v} :=
  ⟨componentSum, densityCover⟩

end Langlands.Endoscopy.Weighted.Unramified
