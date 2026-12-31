import Langlands.Stabilization.Local.WeightedPadic.EllipticKernel
import Langlands.Stabilization.Local.WeightedPadic.EllipticSlice
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Endoscopy.SimultaneousTransfer.RegularOrbit
import Langlands.Analysis.Local.QuotientInvariantComparison
import Langlands.Analysis.Local.QuotientTopology

/-! # From the twisted local trace kernel to elliptic orbital integrals -/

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

namespace Kernel
section Quotients
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {dg : Measure G} {A Z : Subgroup G}

omit [T2Space G] [SecondCountableTopology G] in
/-- Lift a compact set twice, first from `Z \ G` and then along the compact fiber. -/
private theorem lift_compact (m : OrbitMeasure dg A) (n : OrbitMeasure dg Z)
    (hz : IsCompact (leftQuotientMap A '' (Z : Set G)))
    {K : Set (LeftQuotient Z)} (hk : IsCompact K) :
    ∃ C : Set G, IsCompact C ∧ ∀ x, leftQuotientMap Z x ∈ K →
      leftQuotientMap A x ∈ leftQuotientMap A '' C := by
  obtain ⟨D, hD, eD⟩ := leftQuotient_exists_isCompact_image Z n.closed hk
  obtain ⟨B, hB, eB⟩ := leftQuotient_exists_isCompact_image A m.closed hz
  refine ⟨(fun t : G × G => t.1 * t.2) '' (B ×ˢ D),
    (hB.prod hD).image (continuous_fst.mul continuous_snd), ?_⟩
  intro x hx
  rw [← eD] at hx
  obtain ⟨d, hd, he⟩ := hx
  have hxz : x * d⁻¹ ∈ Z := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
  have hxB : leftQuotientMap A (x * d⁻¹) ∈ leftQuotientMap A '' B := by
    rw [eB]
    exact ⟨_, hxz, rfl⟩
  obtain ⟨b, hb, heb⟩ := hxB
  refine ⟨b * d, ⟨(b, d), ⟨hb, hd⟩, rfl⟩, ?_⟩
  have he' : leftQuotientMap A (b * d) = leftQuotientMap A (x * d⁻¹ * d) :=
    congrArg (rightTranslate A d) heb
  rwa [inv_mul_cancel_right] at he'

private theorem measure_comparison (le : A ≤ Z) (m : OrbitMeasure dg A) (n : OrbitMeasure dg Z)
    (hz : IsCompact (leftQuotientMap A '' (Z : Set G))) :
    ∃ c : ℝ, 0 < c ∧ m.ν.map (leftQuotientProjection le) = ENNReal.ofReal c • n.ν := by
  let π := leftQuotientProjection le
  have hπ : Measurable π := (continuous_leftQuotientProjection le).measurable
  have := m.compat.regular
  have := n.compat.regular
  have := leftQuotient_t2Space Z n.closed
  have := leftQuotient_locallyCompactSpace Z
  have : SecondCountableTopology (LeftQuotient Z) :=
    TopologicalSpace.Quotient.secondCountableTopology (leftQuotient_isOpenQuotientMap Z).isOpenMap
  have : SecondCountableTopology Z := TopologicalSpace.Subtype.secondCountableTopology (Z : Set G)
  have : LocallyCompactSpace Z := n.closed.locallyCompactSpace
  have : IsFiniteMeasureOnCompacts (m.ν.map π) := by
    constructor
    intro K hK
    rw [Measure.map_apply hπ hK.isClosed.measurableSet]
    obtain ⟨C, hC, hc⟩ := lift_compact m n hz hK
    refine lt_of_le_of_lt (measure_mono ?_) (hC.image
      (leftQuotient_isOpenQuotientMap A).continuous).measure_lt_top
    intro q hq
    obtain ⟨x, rfl⟩ := (leftQuotient_isOpenQuotientMap A).surjective q
    exact hc x hq
  have hne : m.ν.map π ≠ 0 := (Measure.map_ne_zero_iff hπ.aemeasurable).2 m.compat.nonzero
  refine exists_pos_smul_eq_of_rightInvariant_quotient Z n.closed n.dh (m.ν.map π) n.ν
    hne n.compat.nonzero ?_ n.compat.right_invariant
  intro g
  have h := m.compat.right_invariant g
  have he : rightTranslate Z g ∘ π = π ∘ rightTranslate A g := by
    funext q
    obtain ⟨x, rfl⟩ := (leftQuotient_isOpenQuotientMap A).surjective q
    rfl
  have hg := (n.compat.right_invariant g).measurable
  exact ⟨hg, by rw [Measure.map_map hg hπ, he, ← Measure.map_map hπ h.measurable, h.map_eq]⟩

/-- Descent to the full quotient, including the vanishing for a nontrivial
restriction to the stabilizer. -/
private theorem compare_orbit [dg.IsHaarMeasure] (B : TwistedSpace G G) (hB : B.IsTopological)
    (p : G) (le : A ≤ B.centralizer p) (ha : A ≤ Subgroup.center G)
    (m : OrbitMeasure dg A) (n : OrbitMeasure dg (B.centralizer p))
    (hz : IsCompact (leftQuotientMap A '' (B.centralizer p : Set G)))
    (ω : G →* ℂˣ) (hω : Continuous (fun x => (ω x : ℂ))) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : G → ℂ, Continuous f →
      orbital B p le m ω f = c * orbital B p le_rfl n ω f := by
  obtain ⟨c, hc, hmap⟩ := measure_comparison le m n hz
  refine ⟨c, hc, ?_⟩
  intro f hf
  by_cases hZ : B.centralizer p ≤ ω.ker
  · have hconj : Continuous (fun x => B.conj x p) :=
      hB.continuous_right.comp
        ((hB.continuous_left.comp (continuous_inv.prodMk continuous_const)).prodMk continuous_id)
    have hcont : Continuous (weightedOrbit B p le_rfl ω f) := by
      apply (leftQuotient_isOpenQuotientMap (B.centralizer p)).isQuotientMap.continuous_iff.mpr
      rw [weightedOrbit, dite_eq_left hZ]
      exact hω.mul (hf.comp hconj)
    have hpull : weightedOrbit B p le ω f =
        fun q => weightedOrbit B p le_rfl ω f (leftQuotientProjection le q) := by
      rw [weightedOrbit, dite_eq_left (le.trans hZ), weightedOrbit, dite_eq_left hZ]
      funext q
      obtain ⟨x, rfl⟩ := (leftQuotient_isOpenQuotientMap A).surjective q
      rfl
    unfold orbital
    rw [hpull, ← integral_map (continuous_leftQuotientProjection le).measurable.aemeasurable
      hcont.aestronglyMeasurable, hmap, integral_smul_measure, ENNReal.toReal_ofReal hc.le,
      Complex.real_smul]
  · have hzero : orbital B p le m ω f = 0 := by
      by_contra hne
      apply hZ
      intro z hz'
      have hfix : B.conj z p = p := hz'
      have j : A ≤ B.centralizer (B.conj z p) := by rw [hfix]; exact le
      have he := (orbitalCharacter B p z A A le j dg m m (ContinuousMulEquiv.refl A)
        (fun a => (show Commute z a.val from Subgroup.mem_center_iff.mp (ha a.property) z
          ).inv_mul_cancel.symm) (MeasurePreserving.id m.dh) ω f).1
      have hrep (q : G) (i : A ≤ B.centralizer q) (hq : q = p) :
          orbital B q i m ω f = orbital B p le m ω f := by subst q; rfl
      rw [hrep _ j hfix] at he
      exact inv_eq_one.mp (Units.ext (mul_right_cancel₀ hne (he.symm.trans (one_mul _).symm)))
    rw [hzero, orbital, weightedOrbit, dite_eq_right hZ]
    simp
end Quotients

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F)

private def J (m : OrbitMeasure M.D.dg (fixedCenter M))
    (f : SchwartzBruhat (rationalPoints M.G)) (y : rationalPoints M.G) : ℂ :=
  orbital (rationalTwist M.α) y (fixedCenter_le M y) m M.D.ω f

private theorem pointwise (hZ : CompactEllipticStabilizers)
    (m : OrbitMeasure M.D.dg (fixedCenter M)) (p : Regular M.α) (he : EllipticAt M.α p.val) :
    ∃ c : ℝ, 0 < c ∧ ∀ f, J M m f p.val = c * M.D.fullIntegral p f := by
  obtain ⟨k, hk, h⟩ := compare_orbit (rationalTwist M.α) (rationalTwist_isTopological M.α)
    p.val (fixedCenter_le M p.val) inf_le_left m (M.D.full p) (hZ M p he) M.D.ω M.D.continuous
  let d := Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
    (movingDet (adjointDifferential M.α p.val)))
  have hd : 0 < d := Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos
    ((M.D.model p).semisimple.movingDet_ne_zero M.D.reductive M.D.finiteOrder))
  refine ⟨k / d, div_pos hk hd, fun f => ?_⟩
  rw [J, h f f.continuous, Source.fullIntegral, show sqrtDiscriminant M.α p.val = (d : ℂ) from rfl,
    ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hd.ne']

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem translate_rep {A : Subgroup G} (ha : A ≤ Subgroup.center G) {x g b : G}
    (he : leftQuotientMap A b = leftQuotientMap A (g * x)) :
    leftQuotientMap A (g⁻¹ * b) = leftQuotientMap A x := by
  have hz : g * x * b⁻¹ ∈ A := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  have hc : Commute g (g * x * b⁻¹) := Subgroup.mem_center_iff.mp (ha hz) g
  have he' : x * (g⁻¹ * b)⁻¹ = g * x * b⁻¹ := by
    calc
      _ = g⁻¹ * (g * x * b⁻¹) * g := by rw [← mul_assoc g⁻¹, inv_mul_cancel_left, mul_inv_rev, inv_inv, mul_assoc]
      _ = _ := hc.inv_mul_cancel
  rwa [he']

private theorem uniform_eq (B : Endoscopy.TwistedSpace G G) (hB : B.IsTopological)
    (p : G) (f : G → ℂ) (hf : IsLocallyConstant f) {C : Set G} (hC : IsCompact C) :
    ∀ᶠ y in 𝓝 p, ∀ x ∈ C, f (B.conj x y) = f (B.conj x p) := by
  have hc := Endoscopy.SimultaneousTransfer.TwistedSpace.continuous_conj B hB
  have hp : Continuous (fun z : G × G => B.conj z.1 p) :=
    hc.comp (continuous_fst.prodMk continuous_const)
  have ho : IsOpen {z : G × G | f (B.conj z.1 z.2) = f (B.conj z.1 p)} := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have h := (IsLocallyConstant.iff_eventually_eq _).mp hf
    filter_upwards [hc.continuousAt.eventually (h (B.conj z.1 z.2)),
      hp.continuousAt.eventually (h (B.conj z.1 p))] with t ht ht'
    exact ht.trans (hz.trans ht'.symm)
  obtain ⟨U, V, _, hv, hlu, hpv, h⟩ := generalized_tube_lemma hC
    (isCompact_singleton (x := p)) ho (by
      rintro ⟨x, y⟩ ⟨_, hy⟩
      change y = p at hy
      subst y
      exact rfl)
  filter_upwards [hv.mem_nhds (hpv rfl)] with y hy
  exact fun x hx => h (show (x, y) ∈ U ×ˢ V from ⟨hlu hx, hy⟩)
end

open private RegularSlice.compact_cosets from Langlands.Endoscopy.SimultaneousTransfer.RegularOrbit

private theorem local_bound (hZ : CompactEllipticStabilizers)
    (m : OrbitMeasure M.D.dg (fixedCenter M)) (p : Regular M.α) (he : EllipticAt M.α p.val)
    (f : SchwartzBruhat (rationalPoints M.G)) :
    ∃ C : Set (rationalPoints M.G), IsCompact C ∧ ∀ᶠ y in 𝓝 p.val, ∀ x,
      f ((rationalTwist M.α).conj x y) ≠ 0 →
      leftQuotientMap (fixedCenter M) x ∈ leftQuotientMap (fixedCenter M) '' C := by
  obtain ⟨V, hV, hv⟩ := exists_compact_mem_nhds (1 : rationalPoints M.G)
  obtain ⟨D, hD, hd⟩ := RegularSlice.compact_regular M.D.reductive M.D.finiteOrder
    (M.D.model p) (show IsCompact (tsupport f) from f.hasCompactSupport)
  obtain ⟨L, hL, hl⟩ := RegularSlice.compact_cosets M.D p (M.D.le p) hD
  obtain ⟨B, hB, hb⟩ := lift_compact m (M.D.full p) (hZ M p he) hL
  refine ⟨(fun t : rationalPoints M.G × rationalPoints M.G => t.1⁻¹ * t.2) '' (V ×ˢ B),
    (hV.prod hB).image (continuous_fst.inv.mul continuous_snd), ?_⟩
  filter_upwards [RegularSlice.near_with_conjugator M.D.reductive M.D.finiteOrder p
    hd hv] with y hy
  obtain ⟨q, hq, hz, g, hg, rfl⟩ := hy
  intro x hx
  have hx' : (rationalTwist M.α).conj (g * x) q ∈ tsupport f := by
    rw [Endoscopy.TwistedSpace.conj_mul]
    exact subset_tsupport _ hx
  obtain ⟨b, hbb, heb⟩ := hb _ (hl _ (hq hz _ hx'))
  exact ⟨_, ⟨(g, b), ⟨hg, hbb⟩, rfl⟩, translate_rep (A := fixedCenter M) inf_le_left heb⟩

private def W (f : SchwartzBruhat (rationalPoints M.G)) (y : rationalPoints M.G) :=
  weightedOrbit (rationalTwist M.α) y (fixedCenter_le M y) M.D.ω f

private theorem W_mk (hM : AdmissibleCharacter M) (f : SchwartzBruhat (rationalPoints M.G))
    (y x : rationalPoints M.G) : W M f y (leftQuotientMap (fixedCenter M) x) =
      (M.D.ω x : ℂ) * f ((rationalTwist M.α).conj x y) := by
  rw [W, weightedOrbit, dite_eq_left (fixedCenter_le_ker M hM)]
  rfl

private theorem near (hM : AdmissibleCharacter M) (hZ : CompactEllipticStabilizers)
    (m : OrbitMeasure M.D.dg (fixedCenter M)) (p : Regular M.α) (he : EllipticAt M.α p.val)
    (f : SchwartzBruhat (rationalPoints M.G)) :
    (∀ᶠ y in 𝓝 p.val, W M f y = W M f p.val) ∧
    ∃ K : Set (LeftQuotient (fixedCenter M)), IsCompact K ∧
      ∀ᶠ y in 𝓝 p.val, Function.support (W M f y) ⊆ K := by
  obtain ⟨C, hC, hc⟩ := local_bound M hZ m p he f
  let K := leftQuotientMap (fixedCenter M) '' C
  have hb : ∀ᶠ y in 𝓝 p.val, Function.support (W M f y) ⊆ K := by
    filter_upwards [hc] with y hy
    intro q hq
    obtain ⟨x, rfl⟩ := (leftQuotient_isOpenQuotientMap (fixedCenter M)).surjective q
    apply hy x
    intro e
    apply hq
    rw [W_mk M hM, e, mul_zero]
  refine ⟨?_, K, hC.image (leftQuotient_isOpenQuotientMap (fixedCenter M)).continuous, hb⟩
  filter_upwards [hb, uniform_eq _ (rationalTwist_isTopological M.α) p.val f f.locallyConstant hC]
    with y hy h
  funext q
  by_cases hq : q ∈ K
  · obtain ⟨x, hx, rfl⟩ := hq
    rw [W_mk M hM, W_mk M hM, h x hx]
  · have hp := hb.self_of_nhds
    exact (not_ne_iff.mp (mt (@hy q) hq)).trans (not_ne_iff.mp (mt (@hp q) hq)).symm

private theorem joint_support (hM : AdmissibleCharacter M) (hZ : CompactEllipticStabilizers)
    (m : OrbitMeasure M.D.dg (fixedCenter M))
    (h f : SchwartzBruhat (rationalPoints M.G)) {V : Set (rationalPoints M.G)}
    (hV : IsCompact V) (he : V ⊆ locus M) (hs : Function.support h ⊆ V) :
    HasCompactSupport (Function.uncurry (ellipticKernel M h f)) := by
  have hK : ∃ K : Set (LeftQuotient (fixedCenter M)), IsCompact K ∧
      ∀ y ∈ V, Function.support (W M f y) ⊆ K := by
    refine hV.induction_on (p := fun T => ∃ K : Set (LeftQuotient (fixedCenter M)),
      IsCompact K ∧ ∀ y ∈ T, Function.support (W M f y) ⊆ K)
      ⟨∅, isCompact_empty, by simp⟩ ?_ ?_ ?_
    · rintro S T hST ⟨K, hK, hk⟩
      exact ⟨K, hK, fun y hy => hk y (hST hy)⟩
    · rintro S T ⟨K, hK, hk⟩ ⟨L, hL, hl⟩
      exact ⟨K ∪ L, hK.union hL, fun y hy => hy.elim
        (fun e => (hk y e).trans Set.subset_union_left)
        (fun e => (hl y e).trans Set.subset_union_right)⟩
    · intro y hy
      obtain ⟨K, hK, hprop⟩ := (near M hM hZ m ⟨y, (he hy).1⟩ (he hy).2 f).2
      exact ⟨{t | Function.support (W M f t) ⊆ K}, mem_nhdsWithin_of_mem_nhds hprop,
        K, hK, fun _ e => e⟩
  obtain ⟨K, hK, hk⟩ := hK
  have := leftQuotient_t2Space _ m.closed
  apply HasCompactSupport.of_support_subset_isCompact (hK.prod hV)
  rintro ⟨q, y⟩ hqy
  change star (h y) * W M f y q ≠ 0 at hqy
  have hy : y ∈ V := hs (show h y ≠ 0 from fun e => hqy (by rw [e, star_zero, zero_mul]))
  exact ⟨hk y hy (show W M f y q ≠ 0 from fun e => hqy (by rw [e, mul_zero])), hy⟩

private theorem joint_continuous (hM : AdmissibleCharacter M)
    (h f : SchwartzBruhat (rationalPoints M.G)) :
    Continuous (Function.uncurry (ellipticKernel M h f)) := by
  apply ((leftQuotient_isOpenQuotientMap (fixedCenter M)).prodMap
    IsOpenQuotientMap.id).isQuotientMap.continuous_iff.mpr
  change Continuous (fun z : rationalPoints M.G × rationalPoints M.G =>
    star (h z.2) * weightedOrbit (rationalTwist M.α) z.2 (fixedCenter_le M z.2)
      M.D.ω f (leftQuotientMap (fixedCenter M) z.1))
  simp only [weightedOrbit, dite_eq_left (fixedCenter_le_ker M hM)]
  have hc := Endoscopy.SimultaneousTransfer.TwistedSpace.continuous_conj _
    (rationalTwist_isTopological M.α)
  exact (h.continuous.comp continuous_snd).star.mul
    ((M.D.continuous.comp continuous_fst).mul (f.continuous.comp hc))

private theorem integrate (hM : AdmissibleCharacter M)
    (m : OrbitMeasure M.D.dg (fixedCenter M))
    (h f : SchwartzBruhat (rationalPoints M.G)) {V : Set (rationalPoints M.G)}
    (ho : IsOpen V) (hh : h.val = V.indicator (fun _ => (1 : ℂ)))
    (hk : HasCompactSupport (Function.uncurry (ellipticKernel M h f))) :
    (∫ y in V, J M m f y ∂M.D.dg) =
      ∫ q, ∫ y, ellipticKernel M h f q y ∂M.D.dg ∂m.ν := by
  have := m.compat.regular
  have := leftQuotient_t2Space _ m.closed
  have := leftQuotient_locallyCompactSpace (fixedCenter M)
  have : SecondCountableTopology (LeftQuotient (fixedCenter M)) :=
    TopologicalSpace.Quotient.secondCountableTopology
      (leftQuotient_isOpenQuotientMap (fixedCenter M)).isOpenMap
  have hi : Integrable (Function.uncurry (ellipticKernel M h f)) (m.ν.prod M.D.dg) :=
    (joint_continuous M hM h f).integrable_of_hasCompactSupport hk
  rw [integral_integral_swap hi, ← integral_indicator ho.measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  unfold ellipticKernel
  rw [integral_const_mul, hh]
  by_cases hy : y ∈ V
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, star_one, one_mul]
    rfl
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, star_zero, zero_mul]

private theorem normalize (hM : AdmissibleCharacter M) (hO : OpenElliptic)
    (hZ : CompactEllipticStabilizers) (m : OrbitMeasure M.D.dg (fixedCenter M))
    (p : Regular M.α) : ∃ c : ℝ, EllipticAt M.α p.val → 0 < c ∧
      ∀ f, ∀ᶠ y in 𝓝 p.val, y ∈ locus M ∧ J M m f y = c * M.D.fullIntegral p f := by
  by_cases he : EllipticAt M.α p.val
  · obtain ⟨c, hc, heq⟩ := pointwise M hZ m p he
    refine ⟨c, fun _ => ⟨hc, fun f => ?_⟩⟩
    filter_upwards [(hO M).mem_nhds (show p.val ∈ locus M from ⟨p.property, he⟩),
      (near M hM hZ m p he f).1] with y hy h
    refine ⟨hy, ?_⟩
    rw [← heq f]
    change (∫ q, W M f y q ∂m.ν) = ∫ q, W M f p.val q ∂m.ν
    rw [h]
  · exact ⟨1, fun e => (he e).elim⟩

end Kernel

open Kernel in
/-- Use the fixed center quotient to compute the kernel in either integration order. -/
theorem ellipticKernelReduction : EllipticKernelReduction.{u} := by
  intro hO hZ hE F _ _ _ _ _ M hM
  obtain ⟨m, hexp⟩ := hE M hM
  choose c hc using normalize M hM hO hZ m
  refine ⟨c, J M m, hc, ?_⟩
  intro V hV ho he
  have hs : Function.support (V.indicator (fun _ => (1 : ℂ))) ⊆ V :=
    Set.support_indicator_subset
  let h : SchwartzBruhat (rationalPoints M.G) :=
    ⟨V.indicator (fun _ => (1 : ℂ)), (LocallyConstant.charFn ℂ
      (show IsClopen V from ⟨hV.isClosed, ho⟩)).isLocallyConstant,
      HasCompactSupport.of_support_subset_isCompact hV hs⟩
  obtain ⟨I, iI, dm, a, π, hπ⟩ := hexp h (hs.trans he)
  refine ⟨I, iI, dm, a, π, fun f => ?_⟩
  have hk := joint_support M hM hZ m h f hV he hs
  obtain ⟨hi, heq⟩ := hπ f hk
  exact ⟨hi, (integrate M hM m h f ho rfl hk).trans heq⟩

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
