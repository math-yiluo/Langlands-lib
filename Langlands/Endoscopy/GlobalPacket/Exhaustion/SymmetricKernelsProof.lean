import Langlands.Endoscopy.GlobalPacket.Exhaustion.SymmetricKernels
import Langlands.Global.AdelicL2CommonLevel
import Langlands.Global.FiniteAdelicGroupCompactOpenBasisProof

/-! # Symmetrization of approximate kernels -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped Classical Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Global Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

private theorem haar_of_involutive {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (m : Measure H) [m.IsHaarMeasure]
    (e : H ≃ₜ* H) (hi : Function.Involutive e) : MeasurePreserving e m m := by
  refine ⟨e.continuous.measurable, ?_⟩
  have hcomp : (m.map e).map e = m := by
    have hm : Measurable (e : H → H) := e.continuous.measurable
    rw [Measure.map_map hm hm, hi.comp_self, Measure.map_id]
  have hsym := Measure.haarScalarFactor_map (m.map e) m e
  simp only [hcomp] at hsym
  have he := Measure.haarScalarFactor_eq_mul m (m.map e) m
  rw [Measure.haarScalarFactor_self, hsym] at he
  have hone : (m.map e).haarScalarFactor m = 1 := by
    have hr := congrArg (fun c : NNReal => (c : ℝ)) he
    simp only [NNReal.coe_mul, NNReal.coe_one] at hr
    apply NNReal.eq
    rw [NNReal.coe_one]
    nlinarith [NNReal.coe_nonneg ((m.map e).haarScalarFactor m)]
  rw [Measure.isMulLeftInvariant_eq_smul (m.map e) m, hone, one_smul]

/-- Impose the remaining finitely many conditions, preserving those already imposed. -/
private theorem impose {I X : Type*} (P : X → Prop) (Q : X → I → Prop)
    (step : ∀ x, P x → ∀ i, ∃ y, P y ∧ Q y i ∧ ∀ j, Q x j → Q y j)
    {s : Finset I} (x : X) (hx : P x) (hq : ∀ i ∉ s, Q x i) : ∃ y, P y ∧ ∀ i, Q y i := by
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨x, hx, fun i => hq i (Finset.notMem_empty _)⟩
  | @insert i s _ ih =>
    obtain ⟨y, hy, h, k⟩ := step x hx i
    refine ih y hy (fun j hj => ?_)
    by_cases he : j = i
    · exact he.symm ▸ h
    · exact k j (hq j (by simp [he, hj]))

open scoped CategoryTheory.MonObj

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {D : HeckeData F G} {σ : HeckeData.Symmetries F G}
  {L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))}

local notation "A" => AdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G
local notation "Ai" => InfiniteAdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure A)

private theorem at_self (v : Place F) (x : A) :
    atPlace F G v (changePlace σ v x) = σ v (atPlace F G v x) := by
  simp only [changePlace, HeckeData.awayPart, map_mul, map_inv, atPlace_ofPlace_same,
    inv_mul_cancel, mul_one]

private theorem at_other {v w : Place F} (h : w ≠ v) (x : A) :
    atPlace F G w (changePlace σ v x) = atPlace F G w x := by
  simp only [changePlace, HeckeData.awayPart, map_mul, map_inv, atPlace_ofPlace_of_ne F G v w h,
    inv_one, one_mul]

private theorem continuous_change (v : Place F) : Continuous (changePlace σ v) := by
  have h := continuous_ofPlace F G v
  have k := (atPlace F G v).continuous
  exact (h.comp ((σ v).continuous.comp k)).mul ((h.comp k).inv.mul continuous_id)

private theorem commute_change (v w : Place F) (x : A) :
    changePlace σ v (changePlace σ w x) = changePlace σ w (changePlace σ v x) := by
  by_cases he : w = v
  · rw [he]
  apply ext_atPlace F G
  intro u
  by_cases hv : u = v
  · subst u
    rw [at_self, at_other (Ne.symm he), at_other (Ne.symm he), at_self]
  by_cases hw : u = w
  · subst u
    rw [at_other he, at_self, at_self, at_other he]
  rw [at_other hv, at_other hw, at_other hw, at_other hv]

private theorem inv_change (H : LocalInvolutions D σ L) (v : Place F) :
    Function.Involutive (changePlace σ v) := by
  intro x
  apply ext_atPlace F G
  intro w
  by_cases h : w = v
  · subst w
    rw [at_self, at_self, H.involutive v]
  rw [at_other h, at_other h]

private theorem mul_change (v : Place F) (x y : A) :
    changePlace σ v (x * y) = changePlace σ v x * changePlace σ v y := by
  apply ext_atPlace F G
  intro w
  rw [map_mul]
  by_cases h : w = v
  · subst w
    rw [at_self, map_mul, map_mul, at_self, at_self]
  rw [at_other h, map_mul, at_other h, at_other h]

private def changeEquiv (H : LocalInvolutions D σ L) (v : Place F) : A ≃ₜ* A where
  toFun := changePlace σ v
  invFun := changePlace σ v
  left_inv := inv_change H v
  right_inv := inv_change H v
  map_mul' := mul_change v
  continuous_toFun := continuous_change v
  continuous_invFun := continuous_change v

private theorem symm_iff (f : A → ℂ) :
    f ∈ D.symmetric σ ↔ f ∈ D.space ∧ ∀ v, f ∘ changePlace σ v = f := by
  refine ⟨fun hf => ⟨hf.1, fun v => funext fun x =>
    hf.2 v x _ (at_self v x) (fun _ h => at_other h x)⟩, ?_⟩
  rintro ⟨hf, h⟩
  refine ⟨hf, fun v x y hv hw => ?_⟩
  have hy : y = changePlace σ v x := by
    apply ext_atPlace F G
    intro w
    by_cases e : w = v
    · subst w
      rw [hv, at_self]
    rw [hw w e, at_other e]
  exact hy.symm ▸ (show f (changePlace σ v x) = f x from congrFun (h v) x)

/-- Compact sets meet only the prescribed units outside finitely many places.
At such places a one-place change is left multiplication by an outside element. -/
private theorem off_finite (H : LocalInvolutions D σ L) (cover : HeckeData.Covers L)
    (S : Finset (FinitePlace F)) (C : Set A) (hc : IsCompact C) :
    ∃ s : Finset (Place F), ∀ v ∉ s, ∀ x ∈ C,
      changePlace σ v x * x⁻¹ ∈ outside (G := G) L S := by
  obtain ⟨T, hT⟩ := cover C hc
  obtain ⟨R, hR⟩ := H.unramified
  refine ⟨(Finset.univ.image Sum.inl) ∪ ((S ∪ T ∪ R).image Sum.inr), ?_⟩
  rintro (w | p) hv x hx
  · simp at hv
  have hp : p ∉ S ∧ p ∉ T ∧ p ∉ R := by simpa [not_or, and_assoc] using hv
  have hi : ∀ w : NumberField.InfinitePlace F,
      atPlace F G (.inl w) (changePlace σ (.inr p) x * x⁻¹) = 1 := by
    intro w
    rw [map_mul, map_inv, at_other (by simp), mul_inv_cancel]
  have ho (q : FinitePlace F) (hq : q ≠ p) :
      atPlace F G (.inr q) (changePlace σ (.inr p) x * x⁻¹) = 1 := by
    rw [map_mul, map_inv, at_other (by simpa), mul_inv_cancel]
  refine ⟨?_, fun q hq => ho q (by rintro rfl; exact hp.1 hq), ?_⟩
  · exact (congrArg (infinite F G) (ofFinite_finite_of_atPlace_inl hi)).symm.trans
      (infinite_ofFinite F G _)
  · intro q _
    by_cases he : q = p
    · subst q
      rw [map_mul, map_inv, at_self]
      have h := hT x hx p hp.2.1
      exact (L p).mul_mem (hR p hp.2.2 _ h) ((L p).inv_mem h)
    rw [ho q he]
    exact (L q).one_mem

variable [LocallyOfFiniteType G.X.hom]

private theorem outside_box (levels : HeckeLevelsStatement) (hl : D.CompatibleLevels L)
    {U : Set A} (hu : IsOpen U) (hu1 : 1 ∈ U) :
    ∃ (S : Finset (FinitePlace F)) (C W : Set A), IsCompact C ∧ W ⊆ C ∧
      (IsOpen W ∧ 1 ∈ W ∧ W ⊆ U) ∧
      ∀ k ∈ outside (G := G) L S, ∀ x ∈ W, k * x ∈ W := by
  have hsplit : (split F G).symm ⁻¹' U ∈ 𝓝 (1 : Ai × Af) := by
    apply (split F G).symm.continuous.continuousAt.preimage_mem_nhds
    change U ∈ 𝓝 ((split F G).symm (1 : Ai × Af))
    rw [map_one]
    exact hu.mem_nhds hu1
  rw [show (1 : Ai × Af) = ((1 : Ai), (1 : Af)) from rfl, nhds_prod_eq, Filter.mem_prod_iff]
    at hsplit
  obtain ⟨Vi, hVi, Vf, hVf, hbox⟩ := hsplit
  obtain ⟨O, ho, hop, ho1⟩ := mem_nhds_iff.mp hVi
  obtain ⟨C, hc, h1, hco⟩ := exists_compact_subset hop ho1
  obtain ⟨K, hK, hkv⟩ := (finiteAdelicGroupCompactOpenBasis F G).2.mem_iff.mp hVf
  let b : D.Bound := ⟨⊥, inferInstance, K ⊓ D.Kf, inf_le_right⟩
  obtain ⟨S, -, hs⟩ := (levels D L hl).2.1 b ∅
  let W := (split F G) ⁻¹' (interior C ×ˢ (K : Set Af))
  have hW : IsOpen W ∧ 1 ∈ W ∧ W ⊆ U := by
    refine ⟨(isOpen_interior.prod K.isOpen).preimage (split F G).continuous, ?_, ?_⟩
    · unfold W
      rw [mem_preimage, map_one]
      exact ⟨h1, K.one_mem⟩
    · intro x hx
      have he := hbox (show split F G x ∈ Vi ×ˢ Vf from
        ⟨ho (hco (interior_subset hx.1)), hkv hx.2⟩)
      exact (split F G).symm_apply_apply x ▸ (show (split F G).symm (split F G x) ∈ U from he)
  refine ⟨S, (split F G) ⁻¹' (C ×ˢ (K : Set Af)), W,
    (split F G).toHomeomorph.isCompact_preimage.mpr (hc.prod hK),
    fun _ hx => ⟨interior_subset hx.1, hx.2⟩, hW, ?_⟩
  intro k hk x hx
  have hfk : finite F G k ∈ K := ((hs S le_rfl).1 k hk).1
  change infinite F G (k * x) ∈ interior C ∧ finite F G (k * x) ∈ K
  rw [map_mul, hk.1, one_mul, map_mul]
  exact ⟨hx.1, K.mul_mem hfk hx.2⟩

private theorem shrink {X I : Type*} [TopologicalSpace X] [One X] (t : I → X → X)
    (hc : ∀ i, Continuous (t i)) (h1 : ∀ i, t i 1 = 1)
    (hi : ∀ i, Function.Involutive (t i)) (hm : ∀ i j x, t i (t j x) = t j (t i x))
    {U W : Set X} {s : Finset I} (hW : IsOpen W ∧ 1 ∈ W ∧ W ⊆ U)
    (hs : ∀ i ∉ s, ∀ x ∈ W, t i x ∈ W) :
    ∃ B : Set X, (IsOpen B ∧ 1 ∈ B ∧ B ⊆ U) ∧ ∀ i x, x ∈ B → t i x ∈ B := by
  refine impose (fun B : Set X => IsOpen B ∧ 1 ∈ B ∧ B ⊆ U)
    (fun B v => ∀ x ∈ B, t v x ∈ B) ?_ (s := s) W hW hs
  · rintro B ⟨hb, hb1, hbu⟩ v
    have hv : t v 1 = 1 := h1 v
    refine ⟨B ∩ t v ⁻¹' B, ⟨hb.inter (hb.preimage (hc v)),
      ⟨hb1, show t v 1 ∈ B from by rw [hv]; exact hb1⟩, fun _ hx => hbu hx.1⟩, ?_, ?_⟩
    · intro x hx
      exact ⟨hx.2, show t v (t v x) ∈ B by rw [hi v]; exact hx.1⟩
    · intro w hw x hx
      refine ⟨hw x hx.1, ?_⟩
      rw [mem_preimage, hm v w]
      exact hw _ hx.2

omit [LocallyOfFiniteType G.X.hom] in
private theorem one_change (v : Place F) : changePlace σ v 1 = 1 := by
  apply ext_atPlace F G
  intro w
  by_cases h : w = v
  · subst w
    rw [at_self, map_one, map_one]
  exact at_other h _

private theorem stable_open (levels : HeckeLevelsStatement) (hl : D.CompatibleLevels L)
    (H : LocalInvolutions D σ L) (cover : HeckeData.Covers L)
    {U : Set A} (hu : IsOpen U) (hu1 : 1 ∈ U) :
    ∃ W : Set A, (IsOpen W ∧ 1 ∈ W ∧ W ⊆ U) ∧ ∀ v x, x ∈ W → changePlace σ v x ∈ W := by
  obtain ⟨S, C, W, hc, hwc, hW, hstable⟩ := outside_box levels hl hu hu1
  obtain ⟨s, h⟩ := off_finite H cover S C hc
  refine shrink (changePlace σ) continuous_change one_change (inv_change H) commute_change
    (s := s) hW ?_
  intro v hv x hx
  let k := changePlace σ v x * x⁻¹
  have hk : k ∈ outside (G := G) L S := h v hv x (hwc hx)
  have he : changePlace σ v x = k * x := (inv_mul_cancel_right (changePlace σ v x) x).symm
  rw [he]
  exact hstable k hk x hx


omit [LocallyOfFiniteType G.X.hom] in
private theorem compact_support (hx : D.X = ⊥) {f : A → ℂ} (hf : f ∈ D.space) :
    HasCompactSupport f := by
  obtain ⟨C, hc, h⟩ := hf.2.1
  refine hc.of_isClosed_subset (isClosed_tsupport f) ?_
  apply closure_minimal _ hc.isClosed
  intro x hne
  obtain ⟨y, hy, z, rfl⟩ := h x hne
  have hz : z.val = 1 := Subgroup.mem_bot.mp (hx ▸ z.property)
  rwa [hz, mul_one]

omit [LocallyOfFiniteType G.X.hom] in
private theorem fixed_off (levels : HeckeLevelsStatement) (hl : D.CompatibleLevels L)
    (H : LocalInvolutions D σ L) (cover : HeckeData.Covers L) (hx : D.X = ⊥)
    {f : A → ℂ} (hf : f ∈ D.space) :
    ∃ s : Finset (Place F), ∀ v ∉ s, f ∘ changePlace σ v = f := by
  obtain ⟨b, hb⟩ := hf.2.2.2
  obtain ⟨S, -, hs⟩ := (levels D L hl).2.1 b ∅
  have hlv := (hs S le_rfl).2 f hf hb
  obtain ⟨s, h⟩ := off_finite H cover S (tsupport f) (compact_support hx hf)
  refine ⟨s, fun v hv => funext fun x => ?_⟩
  have eq (y : A) (hy : f y ≠ 0) : f (changePlace σ v y) = f y := by
    have he := (hlv.2 _ (h v hv y (subset_tsupport f hy)) y).1
    rwa [inv_mul_cancel_right] at he
  change f (changePlace σ v x) = f x
  by_cases h₁ : f x = 0
  · by_cases h₂ : f (changePlace σ v x) = 0
    · exact h₂.trans h₁.symm
    · have he := eq _ h₂
      rw [inv_change H v] at he
      exact he.symm
  exact eq _ h₁

private theorem invariantMeasure (H : LocalInvolutions D σ L) (v : Place F) :
    MeasurePreserving (changePlace σ v) dg dg :=
  haar_of_involutive dg (changeEquiv H v) (inv_change H v)

private def Near {X : Type*} [MeasurableSpace X] (m : Measure X) (W : Set X)
    (δ : ℝ) (f : X → ℂ) : Prop :=
  ∃ g : X → ℝ, Integrable g m ∧ (∀ a, 0 ≤ g a) ∧
    (∫ a, g a ∂m) = 1 ∧ Function.support g ⊆ W ∧ (∫ a, ‖f a - (g a : ℂ)‖ ∂m) < δ

private theorem near_average {X : Type*} [MeasurableSpace X] {m : Measure X} {W : Set X}
    {δ : ℝ} {f : X → ℂ} (hf : Integrable f m) (h : Near m W δ f)
    (e : X → X) (hm : MeasurePreserving e m m) (he : MeasurableEmbedding e)
    (hw : ∀ x, e x ∈ W → x ∈ W) :
    Near m W δ ((2 : ℂ)⁻¹ • (f + f ∘ e)) := by
  obtain ⟨g, hg, hp, hi, hs, hd⟩ := h
  have hge : Integrable (fun x => g (e x)) m := hm.integrable_comp_of_integrable hg
  let a := fun x => (2 : ℝ)⁻¹ * (g x + g (e x))
  refine ⟨a, (hg.add hge).const_mul _, fun x => mul_nonneg (by positivity)
    (add_nonneg (hp x) (hp _)), ?_, ?_, ?_⟩
  · unfold a
    rw [integral_const_mul, integral_add hg hge, hm.integral_comp he g, hi]
    norm_num
  · intro x hx
    by_contra hn
    have h₁ : g x = 0 := Classical.byContradiction fun h => hn (hs h)
    have h₂ : g (e x) = 0 := Classical.byContradiction fun h => hn (hw x (hs h))
    exact hx (by simp [a, h₁, h₂])
  · let d := fun x => ‖f x - (g x : ℂ)‖
    have hint : Integrable d m := (hf.sub hg.ofReal).norm
    have hint' : Integrable (fun x => d (e x)) m := hm.integrable_comp_of_integrable hint
    have hb (x : X) : ‖((2 : ℂ)⁻¹ • (f + f ∘ e)) x - (a x : ℂ)‖ ≤
        (2 : ℝ)⁻¹ * (d x + d (e x)) := by
      have eq : ((2 : ℂ)⁻¹ • (f + f ∘ e)) x - (a x : ℂ) =
          (2 : ℂ)⁻¹ * ((f x - (g x : ℂ)) + (f (e x) - (g (e x) : ℂ))) := by
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Function.comp_apply, a,
          Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_ofNat]
        ring
      rw [eq, norm_mul, norm_inv, RCLike.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    refine lt_of_le_of_lt (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) ((hint.add hint').const_mul (2 : ℝ)⁻¹)
      (Filter.Eventually.of_forall hb)) ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hint hint', hm.integral_comp he d]
    change (∫ x, d x ∂m) < δ at hd
    linarith

private theorem symmetric_near (levels : HeckeLevelsStatement) (hl : D.CompatibleLevels L)
    (H : LocalInvolutions D σ L) (cover : HeckeData.Covers L) (hx : D.X = ⊥)
    {W : Set A} (hw : ∀ v x, x ∈ W → changePlace σ v x ∈ W)
    {f : A → ℂ} (hf : f ∈ D.space) {δ : ℝ} (hn : Near dg W δ f) :
    ∃ k, k ∈ D.symmetric σ ∧ Near dg W δ k := by
  obtain ⟨s, h⟩ := fixed_off levels hl H cover hx hf
  have step (b : A → ℂ) (hb : b ∈ D.space ∧ Near dg W δ b) (v : Place F) :
      ∃ c, (c ∈ D.space ∧ Near dg W δ c) ∧ c ∘ changePlace σ v = c ∧
        ∀ w, b ∘ changePlace σ w = b → c ∘ changePlace σ w = c := by
    have hi := hb.1.1.1.integrable_of_hasCompactSupport («μ» := dg) (compact_support hx hb.1)
    have he : MeasurableEmbedding (changePlace σ v) :=
      (changeEquiv H v).toHomeomorph.measurableEmbedding
    refine ⟨(2 : ℂ)⁻¹ • (b + b ∘ changePlace σ v),
      ⟨D.space.smul_mem _ (D.space.add_mem hb.1 (H.preserves v b hb.1)),
        near_average hi hb.2 _ (invariantMeasure H v) he (fun x hy => ?_)⟩, ?_, ?_⟩
    · simpa only [inv_change H v x] using hw v _ hy
    · funext x
      simp only [Function.comp_apply, Pi.smul_apply, Pi.add_apply, inv_change H v x, add_comm]
    · intro w heq
      have he' (x : A) : b (changePlace σ w x) = b x := congrFun heq x
      funext x
      simp only [Function.comp_apply, Pi.smul_apply, Pi.add_apply, he', commute_change v w x]
  obtain ⟨k, ⟨hk, hnear⟩, hi⟩ := impose (fun b => b ∈ D.space ∧ Near dg W δ b)
    (fun b v => b ∘ changePlace σ v = b) step f ⟨hf, hn⟩ h
  exact ⟨k, (symm_iff k).mpr ⟨hk, hi⟩, hnear⟩

theorem symmetricKernels : SymmetricKernelsStatement := by
  intro levels kernels F _ _ G _ _ d hs D hx ht σ L hl cover H
  refine ⟨fun v => ⟨invariantMeasure H v, inv_change H v, mul_change v⟩, symm_iff, ?_⟩
  intro S U hu hu1 δ hδ
  obtain ⟨W, ⟨ho, h1, hw⟩, hinv⟩ := stable_open levels hl H cover hu hu1
  obtain ⟨j, -, hn⟩ := (kernels levels hs D hx ht).2 L hl S W ho h1 δ hδ
  obtain ⟨k, hk, g, hg, hp, hi, hsub, hnear⟩ := symmetric_near levels hl H cover hx hinv
    (f := j.2.val) j.2.property.1.1 (δ := δ) hn
  obtain ⟨b, hb⟩ := hk.1.2.2.2
  obtain ⟨V, hV, hv⟩ := (levels D L hl).2.1 b S
  exact ⟨⟨V, k, (hv V le_rfl).2 k hk.1 hb, hk⟩, hV, g, hg, hp, hi, hsub.trans hw, hnear⟩

end Langlands.Endoscopy.GlobalPacket.Exhaustion
