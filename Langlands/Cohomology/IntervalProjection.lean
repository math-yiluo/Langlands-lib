import Langlands.Cohomology.IntervalGluing
import Langlands.Cohomology.CompactSoft.AcyclicityProof
import Langlands.Sheaf.LocallyConstantFunctions
import Mathlib.Topology.UnitInterval

/-! # Primitives of cocycles along the interval factor of a cylinder -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology

set_option autoImplicit false

universe u

namespace Langlands.Cohomology.IntervalProjection

open IntervalGluing Langlands.Sheaf

variable {X : TopCat.{u}} {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- The cylinder `X × [0,1]`. -/
abbrev cyl (X : TopCat.{u}) : TopCat.{u} := TopCat.of (X × unitInterval)

/-- The projection of the cylinder onto its base. -/
def proj (X : TopCat.{u}) : cyl X ⟶ X := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- The open box `V × (c,d)` in the cylinder, the interval cut down to `[0,1]`. -/
def box (V : Opens X) (c d : ℝ) : Opens (cyl X) where
  carrier := {q | q.1 ∈ V ∧ c < (q.2 : ℝ) ∧ (q.2 : ℝ) < d}
  is_open' := (V.isOpen.preimage continuous_fst).inter
    ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))

theorem mem_box {V : Opens X} {c d : ℝ} {q : cyl X} :
    q ∈ box V c d ↔ q.1 ∈ V ∧ c < (q.2 : ℝ) ∧ (q.2 : ℝ) < d :=
  Iff.rfl

theorem box_mono {V V' : Opens X} {c d c' d' : ℝ} (hV : V' ≤ V) (hc : c ≤ c') (hd : d' ≤ d) :
    box V' c' d' ≤ box V c d := by
  intro q hq
  obtain ⟨h1, h2, h3⟩ := mem_box.mp hq
  exact mem_box.mpr ⟨hV h1, hc.trans_lt h2, h3.trans_le hd⟩

/-- Every open neighbourhood of a point of the cylinder contains a box around it. -/
theorem exists_box_le {W : Opens (cyl X)} {x : X} {t : unitInterval} (h : (x, t) ∈ W) :
    ∃ V : Opens X, x ∈ V ∧ ∃ δ > (0 : ℝ), box V (t - δ) (t + δ) ≤ W := by
  obtain ⟨u, v, hu, hv, hxu, htv, huv⟩ := isOpen_prod_iff.mp W.isOpen x t h
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hv t htv
  refine ⟨⟨u, hu⟩, hxu, δ, hδ, fun q hq => huv ⟨(mem_box.mp hq).1, hball ?_⟩⟩
  obtain ⟨-, h2, h3⟩ := mem_box.mp hq
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A box whose interval contains `[0,1]` contains the whole fiber over its base. -/
theorem preimage_le_box {V : Opens X} {c d : ℝ} (hc : c < 0) (hd : 1 < d) :
    (Opens.map (proj X)).obj V ≤ box V c d := by
  intro q hq
  exact mem_box.mpr ⟨hq, hc.trans_le q.2.2.1, q.2.2.2.trans_lt hd⟩

variable (J : InjectiveResolution (LocallyConstantFunctions.sheaf (cyl X) R M))

/-- The cocycle `z` has a primitive on the box `V × (c,d)`. -/
def ExactOn (n : ℕ) {W : Opens (cyl X)} (z : (J.cocomplex.X (n + 1)).obj.obj (op W))
    (V : Opens X) (c d : ℝ) : Prop :=
  ∃ h : box V c d ≤ W, ∃ w : (J.cocomplex.X n).obj.obj (op (box V c d)),
    dsec J.cocomplex n _ w = rsec J.cocomplex (n + 1) h z

variable {J}

theorem ExactOn.mono {n : ℕ} {W : Opens (cyl X)} {z : (J.cocomplex.X (n + 1)).obj.obj (op W)}
    {V V' : Opens X} {c d c' d' : ℝ} (H : ExactOn J n z V c d) (hV : V' ≤ V) (hc : c ≤ c')
    (hd : d' ≤ d) : ExactOn J n z V' c' d' := by
  obtain ⟨h, w, hw⟩ := H
  have hb := box_mono hV hc hd
  refine ⟨hb.trans h, rsec J.cocomplex n hb w, ?_⟩
  rw [dsec_rsec, hw, rsec_rsec]

/-- A cocycle of positive degree has primitives near every point. -/
theorem local_exact (n : ℕ) {W : Opens (cyl X)} (z : (J.cocomplex.X (n + 1)).obj.obj (op W))
    (hz : dsec J.cocomplex (n + 1) W z = 0) (q : cyl X) (hq : q ∈ W) :
    ∃ (W' : Opens (cyl X)) (h : W' ≤ W), q ∈ W' ∧
      ∃ w : (J.cocomplex.X n).obj.obj (op W'), dsec J.cocomplex n W' w =
        rsec J.cocomplex (n + 1) h z :=
  (TopologicalLocalExactness.exact_iff_locally _).1 (J.exact_succ n) W z hz q hq

/-- Every point of the cylinder has a box around it on which a cocycle is exact. -/
theorem exists_exactOn_near (n : ℕ) {W : Opens (cyl X)}
    (z : (J.cocomplex.X (n + 1)).obj.obj (op W)) (hz : dsec J.cocomplex (n + 1) W z = 0)
    {x : X} {t : unitInterval} (hq : (x, t) ∈ W) :
    ∃ V : Opens X, x ∈ V ∧ ∃ δ > (0 : ℝ), ExactOn J n z V (t - δ) (t + δ) := by
  obtain ⟨W', h, hq', w, hw⟩ := local_exact n z hz (x, t) hq
  obtain ⟨V, hxV, δ, hδ, hb⟩ := exists_box_le hq'
  refine ⟨V, hxV, δ, hδ, hb.trans h, rsec J.cocomplex n hb w, ?_⟩
  rw [dsec_rsec, hw, rsec_rsec]

theorem mem_inf_boxes {V : Opens X} {c₁ d₁ c₂ d₂ : ℝ} {q : cyl X} :
    q ∈ box V c₁ d₁ ⊓ box V c₂ d₂ ↔ q ∈ box V c₁ d₁ ∧ q ∈ box V c₂ d₂ :=
  Iff.rfl

omit [AddCommGroup M] [Module R M] in
/-- A locally constant function on the overlap of two boxes around the level `t` extends to
the first box, by its value at level `t`. -/
theorem exists_lc_extension {V : Opens X} {c₁ d₁ c₂ d₂ : ℝ} {t : unitInterval}
    (hc₁ : c₁ < t) (hd₁ : t < d₁) (hc₂ : c₂ < t) (hd₂ : t < d₂)
    (f : LocallyConstant ↥(box V c₁ d₁ ⊓ box V c₂ d₂) M) :
    ∃ g : LocallyConstant ↥(box V c₁ d₁) M,
      ∀ q : ↥(box V c₁ d₁ ⊓ box V c₂ d₂), g ⟨q.1, (mem_inf_boxes.mp q.2).1⟩ = f q := by
  let φ : C(↥(box V c₁ d₁), ↥(box V c₁ d₁ ⊓ box V c₂ d₂)) :=
    { toFun := fun q => ⟨(q.1.1, t), mem_inf_boxes.mpr
        ⟨mem_box.mpr ⟨(mem_box.mp q.2).1, hc₁, hd₁⟩, mem_box.mpr ⟨(mem_box.mp q.2).1, hc₂, hd₂⟩⟩⟩
      continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
        continuous_const).subtype_mk _ }
  refine ⟨LocallyConstant.comap φ f, fun q => ?_⟩
  obtain ⟨⟨y, s⟩, hq⟩ := q
  obtain ⟨hq₁, hq₂⟩ := mem_inf_boxes.mp hq
  obtain ⟨hy, hs₁, hs₂⟩ := mem_box.mp hq₁
  obtain ⟨-, hs₃, hs₄⟩ := mem_box.mp hq₂
  let S : Set unitInterval := {r | max c₁ c₂ < (r : ℝ) ∧ (r : ℝ) < min d₁ d₂}
  have hS : _root_.IsPreconnected S := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have he : Subtype.val '' S = Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (max c₁ c₂) (min d₁ d₂) := by
      ext r
      constructor
      · rintro ⟨r', hr', rfl⟩
        exact ⟨r'.2, hr'⟩
      · rintro ⟨hr, hr'⟩
        exact ⟨⟨r, hr⟩, hr', rfl⟩
    rw [he]
    exact (Set.ordConnected_Icc.inter Set.ordConnected_Ioo).isPreconnected
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  let ψ : C(S, ↥(box V c₁ d₁ ⊓ box V c₂ d₂)) :=
    { toFun := fun r => ⟨(y, r.1), mem_inf_boxes.mpr
        ⟨mem_box.mpr ⟨hy, (le_max_left _ _).trans_lt r.2.1, r.2.2.trans_le (min_le_left _ _)⟩,
          mem_box.mpr ⟨hy, (le_max_right _ _).trans_lt r.2.1,
            r.2.2.trans_le (min_le_right _ _)⟩⟩⟩
      continuous_toFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _ }
  have hc := (LocallyConstant.comap ψ f).isLocallyConstant.apply_eq_of_preconnectedSpace
    ⟨t, max_lt hc₁ hc₂, lt_min hd₁ hd₂⟩ ⟨s, max_lt hs₁ hs₃, lt_min hs₂ hs₄⟩
  exact hc

/-- Gluing step in degrees at least two. Primitives of `z` on two boxes whose intervals contain
the level `t` give, over a smaller base, a primitive on the box with the outer endpoints. -/
theorem glue_succ (m : ℕ) {W : Opens (cyl X)} (z : (J.cocomplex.X (m + 1 + 1)).obj.obj (op W))
    {x : X} {V₁ V₂ : Opens X} {c₁ d₁ c₂ d₂ : ℝ} {t : unitInterval}
    (H₁ : ExactOn J (m + 1) z V₁ c₁ d₁) (H₂ : ExactOn J (m + 1) z V₂ c₂ d₂)
    (hx₁ : x ∈ V₁) (hx₂ : x ∈ V₂) (hc₁ : c₁ < t) (hd₁ : t < d₁) (hc₂ : c₂ < t) (hd₂ : t < d₂) :
    ∃ V : Opens X, x ∈ V ∧ ExactOn J (m + 1) z V c₁ d₂ := by
  obtain ⟨h₁, w₁, hw₁⟩ := H₁
  obtain ⟨h₂, w₂, hw₂⟩ := H₂
  have hAB₁ : box (V₁ ⊓ V₂) c₁ d₁ ⊓ box (V₁ ⊓ V₂) c₂ d₂ ≤ box V₁ c₁ d₁ :=
    inf_le_left.trans (box_mono inf_le_left le_rfl le_rfl)
  have hAB₂ : box (V₁ ⊓ V₂) c₁ d₁ ⊓ box (V₁ ⊓ V₂) c₂ d₂ ≤ box V₂ c₂ d₂ :=
    inf_le_right.trans (box_mono inf_le_right le_rfl le_rfl)
  obtain ⟨e, he_def⟩ : ∃ e,
      e = rsec J.cocomplex (m + 1) hAB₁ w₁ - rsec J.cocomplex (m + 1) hAB₂ w₂ :=
    ⟨_, rfl⟩
  have he : dsec J.cocomplex (m + 1) _ e = 0 := by
    rw [he_def, map_sub, dsec_rsec, dsec_rsec, hw₁, hw₂, rsec_rsec, rsec_rsec]
    exact sub_self _
  have hq : ((x, t) : cyl X) ∈ box (V₁ ⊓ V₂) c₁ d₁ ⊓ box (V₁ ⊓ V₂) c₂ d₂ :=
    mem_inf_boxes.mpr ⟨mem_box.mpr ⟨⟨hx₁, hx₂⟩, hc₁, hd₁⟩, mem_box.mpr ⟨⟨hx₁, hx₂⟩, hc₂, hd₂⟩⟩
  obtain ⟨W', hW', hq', γ, hγ⟩ := local_exact m e he _ hq
  obtain ⟨V', hxV', δ, hδ, hb'⟩ := exists_box_le hq'
  have hAA : box (V₁ ⊓ V₂ ⊓ V') c₁ (min d₁ (t + δ)) ≤ box V₁ c₁ d₁ :=
    box_mono (inf_le_left.trans inf_le_left) le_rfl (min_le_left _ _)
  have hBB : box (V₁ ⊓ V₂ ⊓ V') (max c₂ (t - δ)) d₂ ≤ box V₂ c₂ d₂ :=
    box_mono (inf_le_left.trans inf_le_right) (le_max_left _ _) le_rfl
  have hC : box (V₁ ⊓ V₂ ⊓ V') c₁ (min d₁ (t + δ)) ⊓ box (V₁ ⊓ V₂ ⊓ V') (max c₂ (t - δ)) d₂ ≤
      W' := by
    intro q hq
    obtain ⟨hqA, hqB⟩ := mem_inf_boxes.mp hq
    obtain ⟨hy, -, h3⟩ := mem_box.mp hqA
    obtain ⟨-, h2, -⟩ := mem_box.mp hqB
    exact hb' (mem_box.mpr ⟨hy.2, (le_max_right _ _).trans_lt h2, h3.trans_le (min_le_right _ _)⟩)
  have hfl : (J.cocomplex.X m).IsFlasque := CompactSoft.isFlasque_of_injective _
  obtain ⟨α, hαd, hαr⟩ := exists_correction J.cocomplex m hfl inf_le_left
    (rsec J.cocomplex (m + 1) hAA w₁) (rsec J.cocomplex m hC γ)
  have hAW : box (V₁ ⊓ V₂ ⊓ V') c₁ (min d₁ (t + δ)) ⊔ box (V₁ ⊓ V₂ ⊓ V') (max c₂ (t - δ)) d₂ ≤
      W := sup_le (hAA.trans h₁) (hBB.trans h₂)
  obtain ⟨ω, hω⟩ := exists_dsec_eq_of_glue J.cocomplex (m + 1)
    (rsec J.cocomplex (m + 1 + 1) hAW z) α (rsec J.cocomplex (m + 1) hBB w₂)
    (by rw [hαd, dsec_rsec, hw₁, rsec_rsec, rsec_rsec])
    (by rw [dsec_rsec, hw₂, rsec_rsec, rsec_rsec])
    (by
      rw [hαr, dsec_rsec, hγ, he_def, map_sub, map_sub]
      repeat rw [rsec_rsec]
      exact sub_sub_cancel _ _)
  have hcov : box (V₁ ⊓ V₂ ⊓ V') c₁ d₂ ≤
      box (V₁ ⊓ V₂ ⊓ V') c₁ (min d₁ (t + δ)) ⊔ box (V₁ ⊓ V₂ ⊓ V') (max c₂ (t - δ)) d₂ := by
    intro q hq
    obtain ⟨hy, h2, h3⟩ := mem_box.mp hq
    rcases lt_or_ge (q.2 : ℝ) t with hlt | hge
    · exact Opens.mem_sup.mpr
        (Or.inl (mem_box.mpr ⟨hy, h2, lt_min (hlt.trans hd₁) (by linarith)⟩))
    · exact Opens.mem_sup.mpr
        (Or.inr (mem_box.mpr ⟨hy, max_lt (hc₂.trans_le hge) (by linarith), h3⟩))
  refine ⟨V₁ ⊓ V₂ ⊓ V', ⟨⟨hx₁, hx₂⟩, hxV'⟩, hcov.trans hAW,
    rsec J.cocomplex (m + 1) hcov ω, ?_⟩
  rw [dsec_rsec, hω, rsec_rsec]

theorem dsec_ι_f_zero (W : Opens (cyl X))
    (a : (((CochainComplex.single₀ _).obj (LocallyConstantFunctions.sheaf (cyl X) R M)).X 0
      ).obj.obj (op W)) :
    dsec J.cocomplex 0 W ((J.ι.f 0).hom.app (op W) a) = 0 := by
  change ((J.ι.f 0 ≫ J.cocomplex.d 0 1).hom.app (op W)) a = 0
  rw [J.ι_f_zero_comp_complex_d]
  rfl

theorem rsec_ι_f_zero {W W' : Opens (cyl X)} (h : W' ≤ W)
    (a : (((CochainComplex.single₀ _).obj (LocallyConstantFunctions.sheaf (cyl X) R M)).X 0
      ).obj.obj (op W)) :
    rsec J.cocomplex 0 h ((J.ι.f 0).hom.app (op W) a) =
      (J.ι.f 0).hom.app (op W') ((((CochainComplex.single₀ _).obj
        (LocallyConstantFunctions.sheaf (cyl X) R M)).X 0).obj.map (homOfLE h).op a) :=
  (NatTrans.naturality_apply (J.ι.f 0).hom (homOfLE h).op a).symm

/-- Gluing step in degree one, using that a locally constant function on the overlap is
constant along the interval and so extends. -/
theorem glue_zero {W : Opens (cyl X)} (z : (J.cocomplex.X (0 + 1)).obj.obj (op W))
    {x : X} {V₁ V₂ : Opens X} {c₁ d₁ c₂ d₂ : ℝ} {t : unitInterval}
    (H₁ : ExactOn J 0 z V₁ c₁ d₁) (H₂ : ExactOn J 0 z V₂ c₂ d₂)
    (hx₁ : x ∈ V₁) (hx₂ : x ∈ V₂) (hc₁ : c₁ < t) (hd₁ : t < d₁) (hc₂ : c₂ < t) (hd₂ : t < d₂) :
    ∃ V : Opens X, x ∈ V ∧ ExactOn J 0 z V c₁ d₂ := by
  obtain ⟨h₁, w₁, hw₁⟩ := H₁
  obtain ⟨h₂, w₂, hw₂⟩ := H₂
  have hA : box (V₁ ⊓ V₂) c₁ d₁ ≤ box V₁ c₁ d₁ := box_mono inf_le_left le_rfl le_rfl
  have hB : box (V₁ ⊓ V₂) c₂ d₂ ≤ box V₂ c₂ d₂ := box_mono inf_le_right le_rfl le_rfl
  have hAB₁ : box (V₁ ⊓ V₂) c₁ d₁ ⊓ box (V₁ ⊓ V₂) c₂ d₂ ≤ box V₁ c₁ d₁ := inf_le_left.trans hA
  have hAB₂ : box (V₁ ⊓ V₂) c₁ d₁ ⊓ box (V₁ ⊓ V₂) c₂ d₂ ≤ box V₂ c₂ d₂ := inf_le_right.trans hB
  obtain ⟨e, he_def⟩ : ∃ e, e = rsec J.cocomplex 0 hAB₁ w₁ - rsec J.cocomplex 0 hAB₂ w₂ :=
    ⟨_, rfl⟩
  have he : dsec J.cocomplex 0 _ e = 0 := by
    rw [he_def, map_sub, dsec_rsec, dsec_rsec, hw₁, hw₂, rsec_rsec, rsec_rsec]
    exact sub_self _
  obtain ⟨f, hf⟩ := TopologicalLocalExactness.exists_section_of_isLimit_fork
    J.ι_f_zero_comp_complex_d J.isLimitKernelFork _ e he
  obtain ⟨g, hg⟩ := exists_lc_extension hc₁ hd₁ hc₂ hd₂
    (show LocallyConstant ↥(box (V₁ ⊓ V₂) c₁ d₁ ⊓ box (V₁ ⊓ V₂) c₂ d₂) M from f)
  let g' : (((CochainComplex.single₀ _).obj (LocallyConstantFunctions.sheaf (cyl X) R M)).X 0
      ).obj.obj (op (box (V₁ ⊓ V₂) c₁ d₁)) := g
  have hgf : (((CochainComplex.single₀ _).obj (LocallyConstantFunctions.sheaf (cyl X) R M)).X 0
      ).obj.map (homOfLE (inf_le_left :
        box (V₁ ⊓ V₂) c₁ d₁ ⊓ box (V₁ ⊓ V₂) c₂ d₂ ≤ box (V₁ ⊓ V₂) c₁ d₁)).op g' = f :=
    LocallyConstant.ext fun q => hg q
  have hAW : box (V₁ ⊓ V₂) c₁ d₁ ⊔ box (V₁ ⊓ V₂) c₂ d₂ ≤ W := sup_le (hA.trans h₁) (hB.trans h₂)
  obtain ⟨ω, hω⟩ := exists_dsec_eq_of_glue J.cocomplex 0 (rsec J.cocomplex (0 + 1) hAW z)
    (rsec J.cocomplex 0 hA w₁ - (J.ι.f 0).hom.app (op (box (V₁ ⊓ V₂) c₁ d₁)) g')
    (rsec J.cocomplex 0 hB w₂)
    (by rw [map_sub, dsec_ι_f_zero, sub_zero, dsec_rsec, hw₁, rsec_rsec, rsec_rsec])
    (by rw [dsec_rsec, hw₂, rsec_rsec, rsec_rsec])
    (by
      rw [map_sub, rsec_ι_f_zero, hgf, hf, he_def]
      repeat rw [rsec_rsec]
      exact sub_sub_cancel _ _)
  have hcov : box (V₁ ⊓ V₂) c₁ d₂ ≤ box (V₁ ⊓ V₂) c₁ d₁ ⊔ box (V₁ ⊓ V₂) c₂ d₂ := by
    intro q hq
    obtain ⟨hy, h2, h3⟩ := mem_box.mp hq
    rcases lt_or_ge (q.2 : ℝ) t with hlt | hge
    · exact Opens.mem_sup.mpr (Or.inl (mem_box.mpr ⟨hy, h2, hlt.trans hd₁⟩))
    · exact Opens.mem_sup.mpr (Or.inr (mem_box.mpr ⟨hy, hc₂.trans_le hge, h3⟩))
  refine ⟨V₁ ⊓ V₂, ⟨hx₁, hx₂⟩, hcov.trans hAW, rsec J.cocomplex 0 hcov ω, ?_⟩
  rw [dsec_rsec, hω, rsec_rsec]

/-- The gluing step in every degree. -/
theorem glue (n : ℕ) {W : Opens (cyl X)} (z : (J.cocomplex.X (n + 1)).obj.obj (op W))
    {x : X} {V₁ V₂ : Opens X} {c₁ d₁ c₂ d₂ : ℝ} {t : unitInterval}
    (H₁ : ExactOn J n z V₁ c₁ d₁) (H₂ : ExactOn J n z V₂ c₂ d₂)
    (hx₁ : x ∈ V₁) (hx₂ : x ∈ V₂) (hc₁ : c₁ < t) (hd₁ : t < d₁) (hc₂ : c₂ < t) (hd₂ : t < d₂) :
    ∃ V : Opens X, x ∈ V ∧ ExactOn J n z V c₁ d₂ := by
  cases n with
  | zero => exact glue_zero z H₁ H₂ hx₁ hx₂ hc₁ hd₁ hc₂ hd₂
  | succ m => exact glue_succ m z H₁ H₂ hx₁ hx₂ hc₁ hd₁ hc₂ hd₂

theorem interval_cases_aux (s t u c₁ d₁ c₂ d₂ : ℝ) (h₁ : c₁ < min s t) (h₂ : max s t < d₁)
    (h₃ : c₂ < min t u) (h₄ : max t u < d₂) :
    (c₁ < min s u ∧ max s u < d₁) ∨ (c₂ < min s u ∧ max s u < d₂) ∨ (s ≤ t ∧ t ≤ u) ∨
      (u ≤ t ∧ t ≤ s) := by
  rw [lt_min_iff] at h₁ h₃
  rw [max_lt_iff] at h₂ h₄
  simp only [lt_min_iff, max_lt_iff]
  rcases le_total s t with hst | hts <;> rcases le_total t u with htu | hut <;>
    rcases le_total s u with hsu | hus
  all_goals first
    | exact Or.inr (Or.inr (Or.inl ⟨by assumption, by assumption⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨by assumption, by assumption⟩))
    | exact Or.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)

/-- A cocycle of positive degree over the inverse image of an open set of the base has a
primitive over the inverse image of a neighbourhood of any given point. -/
theorem exists_primitive_preimage (n : ℕ) {U : Opens X}
    (z : (J.cocomplex.X (n + 1)).obj.obj (op ((Opens.map (proj X)).obj U)))
    (hz : dsec J.cocomplex (n + 1) _ z = 0) {x : X} (hx : x ∈ U) :
    ∃ (V : Opens X) (hVU : V ≤ U), x ∈ V ∧
      ∃ w : (J.cocomplex.X n).obj.obj (op ((Opens.map (proj X)).obj V)),
        dsec J.cocomplex n _ w = rsec J.cocomplex (n + 1) (fun _ hq => hVU hq) z := by
  let P : unitInterval → unitInterval → Prop := fun s u =>
    ∃ V : Opens X, x ∈ V ∧ ∃ c d : ℝ, c < min (s : ℝ) u ∧ max (s : ℝ) u < d ∧
      ExactOn J n z V c d
  have hloc : ∀ t, ∀ᶠ u in 𝓝 t, P t u ∧ P u t := by
    intro t
    obtain ⟨V, hxV, δ, hδ, E⟩ := exists_exactOn_near n z hz (x := x) (t := t) hx
    filter_upwards [Metric.ball_mem_nhds t hδ] with u hu
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hu
    refine ⟨⟨V, hxV, t - δ, t + δ, ?_, ?_, E⟩, ⟨V, hxV, t - δ, t + δ, ?_, ?_, E⟩⟩ <;>
      simp only [lt_min_iff, max_lt_iff] <;> constructor <;> linarith [hu.1, hu.2]
  have htrans : IsTrans unitInterval P := ⟨fun s t u hst htu => by
    obtain ⟨V₁, hx₁, c₁, d₁, h₁, h₂, E₁⟩ := hst
    obtain ⟨V₂, hx₂, c₂, d₂, h₃, h₄, E₂⟩ := htu
    have k₁ := lt_min_iff.mp h₁
    have k₂ := max_lt_iff.mp h₂
    have k₃ := lt_min_iff.mp h₃
    have k₄ := max_lt_iff.mp h₄
    rcases interval_cases_aux s t u c₁ d₁ c₂ d₂ h₁ h₂ h₃ h₄ with
      hc | hc | ⟨hst', htu'⟩ | ⟨hut', hts'⟩
    · exact ⟨V₁, hx₁, c₁, d₁, hc.1, hc.2, E₁⟩
    · exact ⟨V₂, hx₂, c₂, d₂, hc.1, hc.2, E₂⟩
    · obtain ⟨V, hxV, E⟩ := glue n z E₁ E₂ hx₁ hx₂ k₁.2 k₂.2 k₃.1 k₄.1
      refine ⟨V, hxV, c₁, d₂, ?_, ?_, E⟩
      · rw [lt_min_iff]; constructor <;> linarith
      · rw [max_lt_iff]; constructor <;> linarith
    · obtain ⟨V, hxV, E⟩ := glue n z E₂ E₁ hx₂ hx₁ k₃.1 k₄.1 k₁.2 k₂.2
      refine ⟨V, hxV, c₂, d₁, ?_, ?_, E⟩
      · rw [lt_min_iff]; constructor <;> linarith
      · rw [max_lt_iff]; constructor <;> linarith⟩
  obtain ⟨V, hxV, c, d, hc, hd, h, w, hw⟩ := PreconnectedSpace.induction₂' P hloc htrans 0 1
  have hc' : c < 0 := by simpa using hc
  have hd' : 1 < d := by simpa using hd
  have hle : (Opens.map (proj X)).obj (V ⊓ U) ≤ box V c d :=
    fun q hq => preimage_le_box hc' hd' hq.1
  refine ⟨V ⊓ U, inf_le_right, ⟨hxV, hx⟩, rsec J.cocomplex n hle w, ?_⟩
  rw [dsec_rsec, hw, rsec_rsec]

end Langlands.Cohomology.IntervalProjection
