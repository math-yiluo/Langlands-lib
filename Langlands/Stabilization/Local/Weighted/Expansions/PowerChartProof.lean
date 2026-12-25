import Langlands.Stabilization.Local.Weighted.Expansions.PowerChart
import Langlands.Stabilization.Local.Weighted.RationalCharacterProof
import Langlands.Topology.LocallyProfiniteProof
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-! # Power maps and rational character germs

This file proves `PowerChartStatement`, the change of variables `t ↦ t ^ N`
by a common denominator of rational characters, used to compare the
exponential description of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.3.3–4, pp. 282–284, with the integral
characters of II.3.1, pp. 276–277. -/

noncomputable section
open Filter Topology MeasureTheory Langlands.LocalField Langlands.Endoscopy.Weighted.LogGerm
open Langlands.LocalGalois

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u

namespace Powers

private lemma map_local {G H : Type*} [CommGroup G] [CommGroup H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
    (f : G →* H) (hf : IsOpenEmbedding f) (μ : Measure G) (ν : Measure H)
    [μ.IsHaarMeasure] [ν.IsHaarMeasure] :
    map f (𝓝 1 ⊓ ae μ) = 𝓝 1 ⊓ ae ν := by
  have := Measure.IsHaarMeasure.comap (mH := inferInstance) ν hf
  have h : ae μ = ae (ν.comap f) := le_antisymm
    (Measure.absolutelyContinuous_isHaarMeasure μ (ν.comap f)).ae_le
    (Measure.absolutelyContinuous_isHaarMeasure (ν.comap f) μ).ae_le
  have hm : map f (ae (ν.comap f)) = ae (ν.restrict (Set.range f)) := by
    rw [← hf.measurableEmbedding.map_comap]
    ext s
    exact hf.measurableEmbedding.ae_map_iff.symm
  rw [h, Filter.map_inf hf.injective, hm, ae_restrict_eq hf.measurableEmbedding.measurableSet_range,
    hf.map_nhds_eq, map_one, ← inf_assoc]
  exact inf_eq_left.mpr (le_trans inf_le_left (le_principal_iff.mpr
    (hf.isOpen_range.mem_nhds ⟨1, map_one f⟩)))

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {I : Type} [Fintype I] {N : ℕ}

private lemma power_local (hN : 0 < N) :
    map (fun x : F => x ^ N) (𝓝 1) = 𝓝 1 ∧
    ∃ V ∈ 𝓝 (1 : F), Set.InjOn (fun x : F => x ^ N) V := by
  let := localNormedField F
  let := localNormedField_complete F
  have hd : HasStrictDerivAt (fun x : F => x ^ N) (N : F) 1 := by
    simpa using hasStrictDerivAt_pow N (1 : F)
  have hn : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have he := hd.hasStrictFDerivAt_equiv hn
  refine ⟨by simpa using hd.map_nhds_eq hn, ?_⟩
  let e := he.toOpenPartialHomeomorph (fun x : F => x ^ N)
  exact ⟨e.source, e.open_source.mem_nhds he.mem_toOpenPartialHomeomorph_source, e.injOn⟩

private lemma power_torus (hN : 0 < N) :
    IsOpenMap (fun t : Torus F I => t ^ N) ∧
    ∃ W ∈ 𝓝 (1 : Torus F I), Set.InjOn (fun t : Torus F I => t ^ N) W := by
  obtain ⟨hm, V, hv, hi⟩ := power_local (F := F) hN
  constructor
  · have hu : IsOpenMap (fun t : Fˣ => t ^ N) := by
      let := localNormedField F
      let := localNormedField_complete F
      have hv' : map (Units.val : Fˣ → F) (𝓝 1) = 𝓝 1 := Units.isOpenEmbedding_val.map_nhds_eq _
      apply (IsTopologicalGroup.isOpenMap_iff_nhds_one (f := (powMonoidHom N : Fˣ →* Fˣ))).mpr
      apply le_of_eq
      apply map_injective (m := (Units.val : Fˣ → F)) Units.val_injective
      rw [hv', map_map]
      have he : Units.val ∘ (powMonoidHom N : Fˣ →* Fˣ) =
          (fun x : F => x ^ N) ∘ Units.val := by ext; simp
      rw [he, ← map_map, hv', hm]
    exact IsOpenMap.piMap (f := fun _ : I => fun t : Fˣ => t ^ N) (fun _ => hu) (by simp)
  · have hw : ∀ᶠ t : Torus F I in 𝓝 1, ∀ i, (t i : F) ∈ V := by
      refine eventually_all.mpr fun i => ?_
      exact (Units.continuous_val.comp (continuous_apply i)).continuousAt.eventually hv
    refine ⟨_, hw, ?_⟩
    intro x hx y hy he
    funext i
    apply Units.ext
    apply hi (hx i) (hy i)
    simpa using congrArg (fun t : Torus F I => (t i : F)) he

private lemma power_map (hN : 0 < N) :
    map (fun t : Torus F I => t ^ N) (atOne F I) = atOne F I := by
  let := borel (Torus F I)
  have : BorelSpace (Torus F I) := ⟨rfl⟩
  obtain ⟨ho, W, hw, hi⟩ := power_torus (F := F) (I := I) hN
  have : TotallyDisconnectedSpace Fˣ := by
    let := localNormedField F
    let := localNormedField_ultrametric F
    exact Units.isEmbedding_val₀.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨K, hK, hk⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig (Torus F I)).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 W hw
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup K.toSubgroup)
  have : SecondCountableTopology Fˣ := by
    let := localNormedField F
    have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
    exact Units.isEmbedding_val₀.secondCountableTopology
  let i : K →* Torus F I := K.toSubgroup.subtype
  let p : K →* Torus F I := (powMonoidHom N).comp i
  have ei : IsOpenEmbedding i := K.isOpen.isOpenEmbedding_subtypeVal
  have : SecondCountableTopology K := ei.isEmbedding.secondCountableTopology
  have ep : IsOpenEmbedding p := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (ei.continuous.pow N) (fun x y h => Subtype.ext (hi (hk x.property) (hk y.property) h))
    (ho.comp ei.isOpenMap)
  have hi' : map i (𝓝 1 ⊓ ae Measure.haar) = atOne F I :=
    map_local i ei Measure.haar Measure.haar
  exact (congrArg (map (fun t : Torus F I => t ^ N)) hi'.symm).trans
    ((map_map).trans (map_local p ep Measure.haar Measure.haar))

private lemma power_equiv (hN : 0 < N) :
    ∃ e : Germ (atOne F I) ℂ ≃ₗ[ℂ] Germ (atOne F I) ℂ,
      ∀ f, e (germ F I f) = germ F I (f ∘ fun t => t ^ N) := by
  let P := fun t : Torus F I => t ^ N
  let l := atOne F I
  have h : map P l = l := power_map hN
  let g : Germ l ℂ →ₗ[ℂ] Germ l ℂ := {
    toFun := fun v => v.compTendsto P h.le
    map_add' := fun v w => Germ.inductionOn₂ v w fun _ _ => rfl
    map_smul' := fun _ v => Germ.inductionOn v fun _ => rfl }
  have hg : Function.Bijective g := by
    constructor
    · intro v w
      induction v, w using Germ.inductionOn₂ with
      | _ v w =>
        change germ F I (v ∘ P) = germ F I (w ∘ P) → germ F I v = germ F I w
        unfold germ
        intro he
        apply Germ.coe_eq.mpr
        change v =ᶠ[l] w
        rw [← h]
        change (v ∘ P) =ᶠ[l] (w ∘ P)
        exact Germ.coe_eq.mp he
    · intro v
      refine Germ.inductionOn v fun f => ?_
      obtain ⟨_, W, hw, hi⟩ := power_torus (F := F) (I := I) hN
      refine ⟨germ F I (f ∘ Function.invFunOn P W), Germ.coe_eq.mpr ?_⟩
      have hw' : W ∈ l := mem_inf_of_left hw
      filter_upwards [hw'] with t ht
      exact congrArg f (hi.leftInvOn_invFunOn ht)
  exact ⟨LinearEquiv.ofBijective g hg, fun _ => rfl⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private lemma eval_power (m : I → ℤ) (t : Torus F I) (n : ℕ) :
    (eval m (t ^ n) : F) = (eval m t : F) ^ n := by
  rw [← Units.val_pow_eq_pow_val]
  unfold eval
  rw [← Finset.prod_pow]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.pow_apply, ← zpow_natCast, ← zpow_mul,
    mul_comm, zpow_mul, zpow_natCast]

private lemma rational_power (hN : 0 < N) (m : I → ℤ) :
    ∀ᶠ t in 𝓝 (1 : Torus F I),
    rationalEval F (fun i => (m i : ℚ) / N) (t ^ N) = (eval m t : F) := by
  let χ := fun i => (m i : ℚ) / N
  obtain ⟨hlim, hadd, hint, _⟩ := rationalCharacterLaws F (I := I)
  have he (n : ℕ) : ∀ᶠ t in 𝓝 (1 : Torus F I),
      rationalEval F (n • χ) t = rationalEval F χ t ^ n := by
    induction n with
    | zero => simpa [eval] using! hint 0
    | succ n ih =>
      filter_upwards [ih, hadd (n • χ) χ] with t ht ht'
      rw [succ_nsmul, ht', ht, pow_succ]
  have hm : N • χ = fun i => (m i : ℚ) := by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')
  obtain ⟨_, V, hv, hi⟩ := power_local (F := F) hN
  have hp : Tendsto (fun t : Torus F I => t ^ N) (𝓝 1) (𝓝 1) := by
    simpa using! (continuous_id.pow N : Continuous (fun t : Torus F I => t ^ N)).tendsto 1
  have ht : Tendsto (fun t : Torus F I => (eval m t : F)) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (fun t : Torus F I => (eval m t : F)) :=
      Units.continuous_val.comp (continuous_finsetProd _ fun i _ => (continuous_apply i).zpow _)
    simpa [eval] using hc.tendsto 1
  filter_upwards [hp.eventually (he N), hp.eventually (hint m),
    ((hlim χ).comp hp).eventually hv, ht.eventually hv] with t ht₁ ht₂ ht₃ ht₄
  apply hi ht₃ ht₄
  rw [hm, ht₂, eval_power] at ht₁
  exact ht₁.symm

local notation "A" => residueNormalizedAbsoluteValue F

private lemma dist_const {X : Type*} [MetricSpace X] (x : X) :
    Continuous (fun y => dist y x) := continuous_id.dist continuous_const

private lemma abs_power (hN : 0 < N) :
    ∀ᶠ x in 𝓝 (1 : F), A (x ^ N - 1) = A (N : F) * A (x - 1) := by
  have hn : 0 < A (N : F) := (A).pos (Nat.cast_ne_zero.mpr hN.ne')
  have hv : IsNonarchimedean (A) := residueNormalizedAbsoluteValue_add_le_max F
  have hs : Tendsto (fun x : F => ∑ i ∈ Finset.range N, x ^ i) (𝓝 1) (𝓝 (N : F)) := by
    have hc : Continuous (fun x : F => ∑ i ∈ Finset.range N, x ^ i) := by fun_prop
    simpa using hc.tendsto 1
  have hA : Continuous (residueNormalizedAbsoluteValue F) := by
    obtain ⟨m, ht, hd, _⟩ := residueNormalizedMetric F
    have hd' : @Continuous F ℝ m.toUniformSpace.toTopologicalSpace _
        (fun x => @dist F m.toDist x 0) := @dist_const F m 0
    rw [ht] at hd'
    simpa only [hd, sub_zero] using hd'
  have hlim := hA.continuousAt.tendsto.comp (hs.sub (tendsto_const_nhds (x := (N : F))))
  filter_upwards [hlim.eventually (gt_mem_nhds (show A ((N : F) - N) < A (N : F) by
    simpa using hn))] with x hx
  rw [← geom_sum_mul, map_mul]
  congr 1
  simpa using hv.add_eq_left_of_lt (A).map_neg hx

private lemma radius_power (hN : 0 < N) : ∀ᶠ t in 𝓝 (1 : Torus F I),
    coordinateRadius (t ^ N) = A (N : F) * coordinateRadius t := by
  have h : ∀ᶠ t in 𝓝 (1 : Torus F I), ∀ i, A ((t i : F) ^ N - 1) = A (N : F) * A ((t i : F) - 1) := by
    refine eventually_all.mpr fun i => ?_
    have ht : Tendsto (fun t : Torus F I => (t i : F)) (𝓝 1) (𝓝 1) :=
      (Units.continuous_val.comp (continuous_apply i)).continuousAt
    exact ht.eventually (abs_power hN)
  filter_upwards [h] with t ht
  unfold coordinateRadius
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simpa using ht i

private lemma domain_power (hN : 0 < N) (S : Finset (I → ℤ)) (d : Torus F I → ℝ) (c : ℝ) :
    ∀ᶠ t in 𝓝 (1 : Torus F I), (t ^ N ∈ domain S d (A (N : F) * c) ↔
      t ∈ domain S (d ∘ fun t => t ^ N) c) := by
  have h : ∀ᶠ t in 𝓝 (1 : Torus F I), ∀ m ∈ S,
      A ((eval m (t ^ N) : F) - 1) = A (N : F) * A ((eval m t : F) - 1) := by
    refine (eventually_all_finset S).mpr fun m _ => ?_
    have hc : Continuous (fun t : Torus F I => (eval m t : F)) :=
      Units.continuous_val.comp (continuous_finsetProd _ fun i _ => (continuous_apply i).zpow _)
    have ht : Tendsto (fun t : Torus F I => (eval m t : F)) (𝓝 1) (𝓝 1) := by
      simpa [eval] using hc.tendsto 1
    filter_upwards [ht.eventually (abs_power hN)] with t he
    rw [eval_power]
    exact he
  have hn := (A).pos (Nat.cast_ne_zero.mpr hN.ne')
  filter_upwards [h] with t ht
  simp only [domain, Set.mem_ofPred_eq, Function.comp_apply]
  exact forall_congr' fun m => forall_congr' fun hm => by
    rw [ht m hm, mul_assoc, mul_lt_mul_iff_right₀ hn]

private lemma saving_power (hN : 0 < N)
    (hm : map (fun t : Torus F I => t ^ N) (𝓝 1) = 𝓝 1)
    (S : Finset (I → ℤ)) (d : Torus F I → ℝ) (r : ℝ) (f : Torus F I → ℂ) :
    SavingAt S d r f ↔ SavingAt S (d ∘ fun t => t ^ N) r (f ∘ fun t => t ^ N) := by
  let P := fun t : Torus F I => t ^ N
  have hn := (A).pos (Nat.cast_ne_zero.mpr hN.ne')
  constructor
  · intro h c hc
    obtain ⟨C, hC, hb⟩ := h _ (mul_pos hn hc)
    refine ⟨C, hC, ?_⟩
    have ht : Tendsto P (𝓝 1) (𝓝 1) := hm.le
    filter_upwards [ht.eventually hb, domain_power hN S d c] with t h₁ h₂
    exact fun hd => h₁ (h₂.mpr hd)
  · intro h c hc
    obtain ⟨C, hC, hb⟩ := h _ (div_pos hc hn)
    refine ⟨C, hC, ?_⟩
    rw [← hm, eventually_map]
    filter_upwards [hb, domain_power hN S d (c / A (N : F))] with t h₁ h₂
    rw [mul_div_cancel₀ _ hn.ne'] at h₂
    exact fun hd => h₁ (h₂.mp hd)

end Powers
open Powers

/-- Pullback by `t ↦ t ^ N` on a split torus fixes the neighbourhood filter and
the almost everywhere germ filter at one, turns the rational character with
denominator `N` into its integral numerator near one, multiplies the coordinate
radius by `|N|_F` and preserves power-saving equivalence. The residue
characteristic may divide `N`. -/
theorem powerChart : PowerChartStatement.{u} := by
  intro F _ _ _ _ _ I _ N hN
  let P := fun t : Torus F I => t ^ N
  have hm : map P (𝓝 1) = 𝓝 1 := by
    refine le_antisymm ?_ ?_
    · have h : Continuous P := continuous_id.pow N
      change Tendsto P (𝓝 1) (𝓝 1)
      simpa [P] using h.tendsto 1
    · exact (IsTopologicalGroup.isOpenMap_iff_nhds_one (f := (powMonoidHom N :
        Torus F I →* Torus F I))).mp (power_torus hN).1
  refine ⟨hm, power_map hN, power_equiv hN, rational_power hN, radius_power hN, ?_⟩
  intro d hd
  refine ⟨⟨fun t => hd.1 (P t), hd.2.comp (show Tendsto P (𝓝 1) (𝓝 1) from hm.le)⟩, ?_⟩
  intro S f g
  exact exists_congr fun r => and_congr_right fun _ => saving_power hN hm S d r (f - g)

end Langlands.Stabilization.Local.Weighted.Expansions
