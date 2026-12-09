import Langlands.Covering.CentralCoverConvolutionPowers
import Langlands.Global.AdelicSmoothConvolutionApproximation

/-! # Localized normalized test functions on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "A" => AdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G
local notation "μ" => coverHaarMeasure hπ

private theorem ofFinite_finite_eq_of_infinite_eq_one (g : A) (hg : infinite F G g = 1) :
    ofFinite F G (finite F G g) = g := by
  apply (split F G).injective
  simp only [split_apply, infinite_ofFinite, finite_ofFinite, hg]

include hπ in
/-- Every identity neighbourhood on the covering contains a compact finite-level subgroup.
A sufficiently small finite adelic subgroup lifts into a single covering chart. -/
theorem exists_compactFiniteLevel_subset {V : Set E} (hV : V ∈ 𝓝 (1 : E)) :
    ∃ L : Subgroup E, IsFiniteLevelSubgroup π L ∧ IsCompact (L : Set E) ∧ (L : Set E) ⊆ V := by
  obtain ⟨o, ho, hπo⟩ := hπ.isCoveringMap.isLocalHomeomorph (1 : E)
  have hpo (x : E) : π x = o x := congrFun hπo x
  have hsrc : o.source ∈ 𝓝 (1 : E) := o.open_source.mem_nhds ho
  have hmul : Tendsto (fun q : E × E => q.1 * q.2) (𝓝 ((1 : E), (1 : E))) (𝓝 1) :=
    (continuous_fst.mul continuous_snd).tendsto' _ _ (by simp)
  have hnear := hmul hsrc
  rw [nhds_prod_eq] at hnear
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := Filter.mem_prod_iff.mp hnear
  let U := (V ∩ o.source) ∩ ((U₁ ∩ U₂) ∩ (fun x : E => x⁻¹) ⁻¹' o.source)
  have hU : U ∈ 𝓝 (1 : E) :=
    inter_mem (inter_mem hV hsrc) (inter_mem (inter_mem hU₁ hU₂)
      ((continuous_inv.tendsto' 1 1 (inv_one : (1 : E)⁻¹ = 1)) hsrc))
  have hUo : U ⊆ o.source := fun _ hx => hx.1.2
  have hπU : π '' U ∈ 𝓝 (1 : A) := by
    simpa only [map_one] using hπ.isCoveringMap.isOpenMap.image_mem_nhds hU
  have hfin : ofFinite F G ⁻¹' (π '' U) ∈ 𝓝 (1 : Af) := by
    apply (ofFinite F G).continuous.continuousAt.preimage_mem_nhds
    change π '' U ∈ 𝓝 (ofFinite F G 1)
    rwa [map_one]
  obtain ⟨M, hMc, hM⟩ := ((finiteAdelicGroupCompactOpenBasis F G).2.mem_iff).mp hfin
  let J := M.toSubgroup.map (ofFinite F G).toMonoidHom
  have hJU : (J : Set A) ⊆ π '' U := by
    rintro _ ⟨m, hm, rfl⟩
    exact hM hm
  have hi {x y : E} (hx : x ∈ o.source) (hy : y ∈ o.source) (hxy : π x = π y) : x = y := by
    apply o.injOn hx hy
    rwa [← hpo x, ← hpo y]
  let L : Subgroup E :=
    { carrier := U ∩ π ⁻¹' (J : Set A)
      one_mem' := ⟨mem_of_mem_nhds hU, by change π 1 ∈ J; rw [map_one]; exact J.one_mem⟩
      mul_mem' := by
        intro x y hx hy
        have hprod : π (x * y) ∈ J := by rw [map_mul]; exact J.mul_mem hx.2 hy.2
        obtain ⟨z, hz, hzπ⟩ := hJU hprod
        have hxy : x * y ∈ o.source :=
          hU₁₂ (show (x, y) ∈ U₁ ×ˢ U₂ from ⟨hx.1.2.1.1, hy.1.2.1.2⟩)
        exact ⟨hi (hUo hz) hxy hzπ ▸ hz, hprod⟩
      inv_mem' := by
        intro x hx
        have hinv : π x⁻¹ ∈ J := by rw [map_inv]; exact J.inv_mem hx.2
        obtain ⟨z, hz, hzπ⟩ := hJU hinv
        have he : z = x⁻¹ := hi (hUo hz) hx.1.2.2 hzπ
        exact ⟨he ▸ hz, hinv⟩ }
  refine ⟨L, ⟨?_, ?_⟩, ?_, fun _ hx => hx.1.1.1⟩
  · intro l hl
    obtain ⟨m, hm, he⟩ := hl.2
    rw [← he]
    exact infinite_ofFinite F G m
  · have hMpre : (fun x : E => finite F G (π x)) ⁻¹' (M : Set Af) ∈ 𝓝 (1 : E) :=
      (M.isOpen.preimage ((finite F G).continuous.comp hπ.isCoveringMap.continuous)).mem_nhds (by
        change finite F G (π 1) ∈ M
        simp only [map_one]
        exact M.one_mem)
    refine ⟨_, inter_mem hU hMpre, fun y hy hyInf => ⟨hy.1, ?_⟩⟩
    exact ⟨finite F G (π y), hy.2, ofFinite_finite_eq_of_infinite_eq_one (π y) hyInf⟩
  · have hJc : IsCompact (J : Set A) := hMc.image (ofFinite F G).continuous
    have hJt : (J : Set A) ⊆ o.target := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := hJU ha
      rw [hpo]
      exact o.map_source (hUo hx)
    have himage : o.symm '' (J : Set A) = L := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨y, hy, rfl⟩ := hJU ha
        rw [hpo y, o.left_inv (hUo hy)]
        exact ⟨hy, ha⟩
      · intro hx
        refine ⟨π x, hx.2, ?_⟩
        rw [hpo, o.left_inv (hUo hx.1)]
    rw [← himage]
    exact hJc.image_of_continuousOn (o.continuousOn_symm.mono hJt)

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)

/-- Every identity neighbourhood in a finite central covering contains the support
of a nonnegative test function of integral one. -/
def CoverNormalizedTestFunctionStatement : Prop :=
  have := hsmooth
  ∀ (V : Set E), V ∈ 𝓝 (1 : E) →
    ∃ h : E → ℝ, IsCoverTestFunction π (fun x => (h x : ℂ)) ∧
      tsupport h ⊆ V ∧ (∀ x, 0 ≤ h x) ∧ (∫ x, h x ∂μ) = 1

theorem exists_normalizedCoverTestFunction :
    CoverNormalizedTestFunctionStatement hπ hsmooth := by
  intro V hV
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  obtain ⟨o, ho, hπo⟩ := hπ.isCoveringMap.isLocalHomeomorph (1 : E)
  have hpo (x : E) : π x = o x := congrFun hπo x
  have hopen : o.source ∈ 𝓝 (1 : E) := o.open_source.mem_nhds ho
  have himg : π '' (V ∩ o.source) ∈ 𝓝 (1 : A) := by
    simpa only [map_one] using hπ.isCoveringMap.isOpenMap.image_mem_nhds (inter_mem hV hopen)
  obtain ⟨b, hb, hbsub, hbpos, hbMass⟩ := exists_normalizedAdelicTestFunction hsmooth himg
  let C := o.symm '' tsupport b
  have hbTarget : tsupport b ⊆ o.target := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := hbsub ha
    rw [hpo]
    exact o.map_source hx.2
  have hbSupport : tsupport (fun x => (b x : ℂ)) = tsupport b := by
    apply congrArg (closure : Set A → Set A)
    ext x
    simp only [Function.mem_support]
    exact not_congr ⟨fun h => Complex.ofReal_injective (h.trans Complex.ofReal_zero.symm),
      fun h => h ▸ Complex.ofReal_zero⟩
  have hbCompact : IsCompact (tsupport b) := hbSupport ▸ hb.2.1.isCompact
  have hCc : IsCompact C :=
    hbCompact.image_of_continuousOn (o.continuousOn_symm.mono hbTarget)
  have hCsub : C ⊆ V ∩ o.source := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hbsub ha
    rwa [hpo, o.left_inv hz.2]
  let f : E → ℝ := o.source.indicator (b ∘ π)
  have hfZero {x : E} (hx : x ∉ C) : f x = 0 := by
    by_cases hxo : x ∈ o.source
    · rw [show f x = b (π x) from indicator_of_mem hxo _]
      apply image_eq_zero_of_notMem_tsupport
      intro hn
      exact hx ⟨π x, hn, by rw [hpo, o.left_inv hxo]⟩
    · exact indicator_of_notMem hxo _
  have hbc : Continuous b := by
    simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.comp hb.1.1
  have hfc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ o.source
    · apply (hbc.comp hπ.isCoveringMap.continuous).continuousAt.congr
      filter_upwards [o.open_source.mem_nhds hx] with y hy
      exact (indicator_of_mem hy _).symm
    · have hxo : x ∈ Cᶜ := fun h => hx (hCsub h).2
      apply ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const
      filter_upwards [hCc.isClosed.isOpen_compl.mem_nhds hxo] with y hy
      exact (hfZero hy).symm
  have hfsupport : tsupport f ⊆ C :=
    closure_minimal (fun x hx => by_contra fun hn => hx (hfZero hn)) hCc.isClosed
  have hfs : HasCompactSupport f := hCc.of_isClosed_subset isClosed_closure hfsupport
  have hfpos (x : E) : 0 ≤ f x := indicator_nonneg (fun a _ => hbpos (π a)) _
  obtain ⟨y, hy⟩ : ∃ y : A, b y ≠ 0 := by
    by_contra! h
    rw [show b = 0 from funext h] at hbMass
    simp only [Pi.zero_apply, integral_zero] at hbMass
    exact zero_ne_one hbMass
  have hyS := hbTarget (subset_tsupport _ hy)
  have hxS : o.symm y ∈ o.source := o.map_target hyS
  have hfneq : f (o.symm y) ≠ 0 := by
    rw [show f (o.symm y) = b (π (o.symm y)) from indicator_of_mem hxS _, hpo, o.right_inv hyS]
    exact hy
  have hmass : 0 < ∫ x, f x ∂μ := hfc.integral_pos_of_hasCompactSupport_nonneg_nonzero hfs hfpos hfneq
  let c := (∫ x, f x ∂μ)⁻¹
  let k (x : E) := c * f x
  have hks : tsupport k ⊆ C := tsupport_mul_subset_right.trans hfsupport
  have hkCompact : HasCompactSupport k := hCc.of_isClosed_subset isClosed_closure hks
  have hkc : Continuous k := continuous_const.mul hfc
  refine ⟨k, ?_, hks.trans (fun _ hx => (hCsub hx).1), fun x => mul_nonneg (inv_nonneg.mpr hmass.le) (hfpos x), ?_⟩
  · obtain ⟨Lr, hLr, hbr⟩ := hb.1.2.2
    obtain ⟨Ll, hLl, hbl⟩ := hb.2.2
    have htrans : ∃ W ∈ 𝓝 (1 : E), ∀ x ∈ C, ∀ y ∈ W, x * y ∈ o.source ∧ y * x ∈ o.source := by
      let S : Set (E × E) := {q | q.1 * q.2 ∈ o.source ∧ q.2 * q.1 ∈ o.source}
      have hSo : IsOpen S := (o.open_source.preimage continuous_mul).inter
        (o.open_source.preimage (continuous_snd.mul continuous_fst))
      have hCS : C ×ˢ ({1} : Set E) ⊆ S := by
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        change y = 1 at hy
        subst y
        exact ⟨by simpa using (hCsub hx).2, by simpa using (hCsub hx).2⟩
      obtain ⟨U, W, _, hWo, hU, hW, hUW⟩ := generalized_tube_lemma hCc isCompact_singleton hSo hCS
      exact ⟨W, hWo.mem_nhds (hW (mem_singleton 1)), fun x hx y hy =>
        hUW (show (x, y) ∈ U ×ˢ W from ⟨hU hx, hy⟩)⟩
    obtain ⟨W, hW, hsafe⟩ := htrans
    have hfinite : (fun x : E => finite F G (π x)) ⁻¹' ((Lr : Set Af) ∩ (Ll : Set Af)) ∈ 𝓝 (1 : E) :=
      ((hLr.inter hLl).preimage ((finite F G).continuous.comp hπ.isCoveringMap.continuous)).mem_nhds
        (by change finite F G (π 1) ∈ (Lr : Set Af) ∩ (Ll : Set Af); simp only [map_one]; exact ⟨Lr.one_mem, Ll.one_mem⟩)
    obtain ⟨L, hL, -, hLW⟩ := exists_compactFiniteLevel_subset hπ (inter_mem hW hfinite)
    have hr (l : E) (hl : l ∈ L) (x : E) (hx : x ∈ C) : f (x * l) = f x := by
      rw [show f (x * l) = b (π (x * l)) from indicator_of_mem (hsafe x hx l (hLW hl).1).1 _,
        show f x = b (π x) from indicator_of_mem (hCsub hx).2 _, map_mul,
        ← ofFinite_finite_eq_of_infinite_eq_one (π l) (hL.1 l hl)]
      exact Complex.ofReal_injective (hbr _ (hLW hl).2.1 (π x))
    have hlft (l : E) (hl : l ∈ L) (x : E) (hx : x ∈ C) : f (l * x) = f x := by
      rw [show f (l * x) = b (π (l * x)) from indicator_of_mem (hsafe x hx l (hLW hl).1).2 _,
        show f x = b (π x) from indicator_of_mem (hCsub hx).2 _, map_mul,
        ← ofFinite_finite_eq_of_infinite_eq_one (π l) (hL.1 l hl)]
      exact Complex.ofReal_injective (hbl _ (hLW hl).2.2 (π x))
    refine ⟨⟨Complex.continuous_ofReal.comp hkc, ?_, L, hL, ?_⟩,
      hkCompact.comp_left Complex.ofReal_zero, L, hL, ?_⟩
    · intro x
      by_cases hx : x ∈ C
      · let s₀ : InfinitePlotSmoothFunctions F G :=
          ⟨functionInfiniteSlice F G (fun a => (b a : ℂ)) (finite F G (π x)), hb.1.2.1 _⟩
        let s := (c : ℂ) • plotSmoothLeftTranslation F G (infinite F G (π x)) s₀
        refine ⟨s, ?_⟩
        have hn : (fun y : E => x * y) ⁻¹' o.source ∈ 𝓝 (1 : E) :=
          ((o.open_source.preimage (continuous_const.mul continuous_id)).mem_nhds (by
            change x * 1 ∈ o.source
            simpa only [mul_one] using (hCsub hx).2))
        filter_upwards [hn] with y hy z hz
        have hxy : π (x * y) = pair F G (infinite F G (π x) * z) (finite F G (π x)) := by
          apply (split F G).injective
          simp only [split_apply, map_mul, hz, infinite_ofInfinite, finite_ofInfinite,
            infinite_pair, finite_pair]
          change (_, (finite F G) (π x) * 1) = (_, (finite F G) (π x))
          rw [mul_one]
        change ((c * f (x * y) : ℝ) : ℂ) =
          (c : ℂ) * (b (pair F G (infinite F G (π x) * z) (finite F G (π x))) : ℂ)
        rw [show f (x * y) = b (π (x * y)) from
          indicator_of_mem (show x * y ∈ o.source from hy) _, hxy, Complex.ofReal_mul]
      · refine ⟨0, ?_⟩
        have hn : (fun y : E => x * y) ⁻¹' Cᶜ ∈ 𝓝 (1 : E) :=
          (hCc.isClosed.isOpen_compl.preimage (continuous_const.mul continuous_id)).mem_nhds (by
            change x * 1 ∈ Cᶜ
            rw [mul_one]
            exact hx)
        filter_upwards [hn] with y hy z _
        change ((c * f (x * y) : ℝ) : ℂ) = 0
        rw [hfZero hy, mul_zero, Complex.ofReal_zero]
    · intro l hl x
      have heq : f (x * l) = f x := by
        by_cases hx : x ∈ C
        · exact hr l hl x hx
        · by_cases hxl : x * l ∈ C
          · simpa only [mul_inv_cancel_right] using (hr l⁻¹ (L.inv_mem hl) (x * l) hxl).symm
          · rw [hfZero hx, hfZero hxl]
      simp only [k, heq]
    · intro l hl x
      have heq : f (l * x) = f x := by
        by_cases hx : x ∈ C
        · exact hlft l hl x hx
        · by_cases hxl : l * x ∈ C
          · simpa only [inv_mul_cancel_left] using (hlft l⁻¹ (L.inv_mem hl) (l * x) hxl).symm
          · rw [hfZero hx, hfZero hxl]
      simp only [k, heq]
  · change (∫ x, c * f x ∂μ) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hmass.ne'

end Langlands.Covering.CentralCover
