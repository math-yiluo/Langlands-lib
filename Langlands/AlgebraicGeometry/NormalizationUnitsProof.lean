import Langlands.AlgebraicGeometry.Modules.PullbackAffineSections
import Langlands.AlgebraicGeometry.Modules.SectionPullbackBridge
import Langlands.AlgebraicGeometry.Modules.BiCech.Cup
import Langlands.AlgebraicGeometry.Modules.TensorLocalUnitFactorizationProof
import Langlands.AlgebraicGeometry.Picard.DualNumberAffineFrames
import Mathlib.Topology.Sheaves.AddCommGrpCat
import Langlands.AlgebraicGeometry.NormalizationUnits
import Langlands.AlgebraicGeometry.SimultaneousNormalizationDimension
import Langlands.AlgebraicGeometry.SchemeLocalFiberDimension
import Langlands.AlgebraicGeometry.Picard.FinitePointsGeneratingSection
import Langlands.AlgebraicGeometry.Picard.CocycleLineBundleFrame
import Langlands.AlgebraicGeometry.Picard.CocycleLineBundlePullback
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_isFrameOn_of_pullback_iso_unit
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.LocallyProjective
import StacksFrontier.AlgebraicGeometry.Curves.GlueingSquishing.PushforwardCokernelVanishing
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # Units and framed lines on the normalization of a curve

`NormalizationUnits.descend` glues a line from local frames with liftable transitions.
`NormalizationUnits.essential` applies this to the normalization of a curve.
`NormalizationUnits.classification` needs only injectivity on sections of the structure sheaf.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AlgebraicGeometry.NormalizationUnits
open Picard Picard.CocycleGluing Scheme.Modules

variable {Y Z : Scheme.{u}} (ξ : Z ⟶ Y)

lemma dominant_of_curve (h : IsCurveNormalization ξ) : IsDominant ξ := by
  obtain ⟨_, _, D, hd, _, hi⟩ := h
  rw [isDominant_iff]
  refine hd.mono ?_
  intro x hx
  obtain ⟨z, hz⟩ := (ξ ∣_ D).surjective (⟨x, hx⟩ : D.toScheme)
  refine ⟨z.val, ?_⟩
  exact (morphismRestrict_base_coe ξ D z).symm.trans (congrArg Subtype.val hz)

abbrev up {U : Y.Opens} := Units.map (ξ.app U).hom.toMonoidHom

lemma up_cocycle {ι : Type u} {T : ι → Y.Opens}
    (g : ∀ i j, Γ(Y, T i ⊓ T j)ˣ) (i j : ι) :
    up ξ (g i j) = pullbackCocycle ξ g i j := by
  apply Units.ext
  change ξ.app _ _ = ξ.appLE _ _ _ _
  rw [Scheme.Hom.app_eq_appLE]

variable (hξ : ∀ U, Function.Injective (ξ.app U))
include hξ

lemma reflect_cocycle {ι : Type u} {T : ι → Y.Opens}
    {g : ∀ i j, Γ(Y, T i ⊓ T j)ˣ} (hg : IsCocycle (pullbackCocycle ξ g)) :
    IsCocycle g := by
  intro i j k
  apply hξ (T i ⊓ T j ⊓ T k)
  have e := hg i j k
  simp only [res_pullbackCocycle] at e
  rw [map_mul]
  simp only [Scheme.Hom.app_eq_appLE, appLE_res]
  exact e

/-- Descent with prescribed frames. It suffices that every transition unit lifts. -/
theorem descend {ι : Type u} (T : ι → Y.Opens) (hT : iSup T = ⊤)
    (M : Z.Modules) (e : ∀ i, Γ(M, ξ ⁻¹ᵁ T i)) (he : ∀ i, IsFrameOn (e i) (ξ ⁻¹ᵁ T i))
    (lift : ∀ i j, ∃ a : Γ(Y, T i ⊓ T j)ˣ, up ξ a = frameCocycle e he i j) :
    ∃ (L : LineBundle Y) (s : ∀ i, Γ(L.obj, T i))
      (φ : (Scheme.Modules.pullback ξ).obj L.obj ≅ M),
      (∀ i, IsFrameOn (s i) (T i)) ∧
      ∀ i, φ.hom.app (ξ ⁻¹ᵁ T i) (pullbackLocalSection ξ (s i)) = e i := by
  choose g hg using lift
  have ht : IsTransition e (pullbackCocycle ξ g) := by
    have h : pullbackCocycle ξ g = frameCocycle e he := by
      funext i j
      exact (up_cocycle ξ g i j).symm.trans (hg i j)
    rw [h]
    exact isTransition_frameCocycle he
  have hc := reflect_cocycle ξ hξ (isCocycle_of_isTransition he ht)
  let d := frameIso he ht (ξ.iSup_preimage_eq_top hT)
  refine ⟨⟨glued g, isLocallyFreeRankOne_glued g hT hc⟩, fun i => genSec g hc i le_rfl,
    pullbackIso ξ g hT hc ≪≫ d.symm, isFrameOn_genSec g hc, fun i => ?_⟩
  change d.inv.app _ ((pullbackIso ξ g hT hc).hom.app _
    (pullbackLocalSection ξ (genSec g hc i le_rfl))) = _
  rw [pullbackIso_hom_app_genSec]
  exact (frameIso_inv_app_genSec he ht _ _ i le_rfl).trans (mres_self _ _)

omit hξ in
lemma frame_near_fibre [IsFinite ξ] (M : LineBundle Z) (x : Y) :
    ∃ U : Y.Opens, x ∈ U ∧ ∃ s : Γ(M.obj, ξ ⁻¹ᵁ U), IsFrameOn s (ξ ⁻¹ᵁ U) := by
  obtain ⟨A, hA, hx, -⟩ : ∃ A : Y.Opens, IsAffineOpen A ∧ x ∈ A ∧ A ≤ ⊤ :=
    Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (show x ∈ (⊤ : Y.Opens) from trivial)
  have : IsAffine (ξ ⁻¹ᵁ A).toScheme := hA.preimage ξ
  let N := (LineBundle.pullback (ξ ⁻¹ᵁ A).ι).obj M
  obtain ⟨W, σ, hxW, hW⟩ := FinitePointsGeneratingSection.exists_nbhd_le_trivializationOpen
    (ξ ∣_ A) N ⟨x, hx⟩
  let U := A.ι ''ᵁ W
  have hUA : U ≤ A := by rintro _ ⟨y, _, rfl⟩; exact y.2
  let q := Z.homOfLE (ξ.preimage_mono hUA)
  have hq : Set.range q ⊆ ((ξ ∣_ A) ⁻¹ᵁ W : Set (ξ ⁻¹ᵁ A).toScheme) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨y, hy, he⟩ := z.2
    change (ξ ∣_ A) (q z) ∈ W
    have h : (ξ ∣_ A) (q z) = y := by
      apply Subtype.ext
      rw [morphismRestrict_base_coe, show (q z).val = z.val from Z.homOfLE_apply _ z]
      exact he.symm
    exact h.symm ▸ hy
  obtain ⟨d⟩ := FinitePointsGeneratingSection.nonempty_pullback_iso_of_le_trivializationOpen
    N σ q (hq.trans hW)
  have eq : q ≫ (ξ ⁻¹ᵁ A).ι = (ξ ⁻¹ᵁ U).ι := Scheme.homOfLE_ι _ _
  refine ⟨U, ⟨⟨x, hx⟩, hxW, rfl⟩, exists_isFrameOn_of_pullback_iso_unit _ ?_⟩
  exact (pullbackCongr eq.symm).app M.obj ≪≫
    ((pullbackComp q (ξ ⁻¹ᵁ A).ι).app M.obj).symm ≪≫ d

omit hξ in
lemma frame_avoiding [IsFinite ξ] [IsNoetherian Y] (M : LineBundle Z)
    (hdim : SchemeFiberGeometry.HasPureDimension Y 1) (D : Y.Opens) (hd : Dense (D : Set Y))
    (x : Y) : ∃ U : Y.Opens, x ∈ U ∧ (∀ z ∈ U, z ∉ D → z = x) ∧
      ∃ s : Γ(M.obj, ξ ⁻¹ᵁ U), IsFrameOn s (ξ ⁻¹ᵁ U) := by
  have dim : topologicalKrullDim Y = 1 := by
    rw [SchemeFiberGeometry.topologicalKrullDim_eq_iSup_irreducibleComponents]
    refine le_antisymm (iSup_le fun C => ?_) (le_iSup_of_le
      (⟨_, irreducibleComponent_mem_irreducibleComponents x⟩ : irreducibleComponents Y) ?_)
    · simpa using (hdim C.1 C.2).le
    · simpa using (hdim _ (irreducibleComponent_mem_irreducibleComponents x)).ge
  let B := (D : Set Y)ᶜ \ {x}
  have hb : B.Finite := (SimultaneousNormalization.finite_compl dim D hd).sdiff
  have hc : IsClosed B := by
    have h := hb.isClosed_biUnion (f := fun z => ({z} : Set Y))
      fun z hz => SimultaneousNormalization.closed_compl dim D hd z hz.1
    simpa only [Set.biUnion_of_singleton] using h
  obtain ⟨V, hx, s, hs⟩ := frame_near_fibre ξ M x
  let U : Y.Opens := V ⊓ ⟨Bᶜ, hc.isOpen_compl⟩
  have e := ξ.preimage_mono (show U ≤ V from inf_le_left)
  refine ⟨U, ⟨hx, fun h => h.2 rfl⟩, fun z hz h => ?_, _, (hs.map (homOfLE e)).mono e⟩
  exact Classical.byContradiction fun hne => hz.2 ⟨h, hne⟩

omit hξ in
lemma cover (T : Y → Y.Opens) (h : ∀ i, i ∈ T i) : iSup T = ⊤ := by
  refine top_unique fun i _ => ?_
  exact Opens.mem_iSup.mpr ⟨i, h i⟩

/-- Each line on the normalization descends. Distinct members of the cover meet only
in the isomorphism locus, so all off-diagonal transitions lift. -/
theorem essential [IsNoetherian Y] (hdim : SchemeFiberGeometry.HasPureDimension Y 1)
    (h : IsCurveNormalization ξ) (M : LineBundle Z) :
    ∃ L : LineBundle Y, Nonempty ((LineBundle.pullback ξ).obj L ≅ M) := by
  classical
  obtain ⟨_, _, D, hd, _, hi⟩ := h
  choose T hx hbad e he using frame_avoiding ξ M hdim D hd
  have lift : ∀ i j, ∃ a : Γ(Y, T i ⊓ T j)ˣ, up ξ a = frameCocycle e he i j := by
    intro i j
    by_cases hij : i = j
    · subst j
      refine ⟨1, ?_⟩
      rw [map_one]
      apply Units.ext
      exact (frameCoeff_frame (he i) (show ξ ⁻¹ᵁ T i ⊓ ξ ⁻¹ᵁ T i ≤ ξ ⁻¹ᵁ T i from inf_le_left)
        ).symm
    have hle : T i ⊓ T j ≤ D := by
      intro z hz
      exact Classical.byContradiction fun hzD => hij ((hbad i z hz.1 hzD).symm.trans (hbad j z hz.2 hzD))
    have := Stacks.GlueSquishFactor.isIso_app_of_isIso_morphismRestrict ξ D _ hle
    refine ⟨Units.map (inv (ξ.app (T i ⊓ T j))).hom.toMonoidHom (frameCocycle e he i j), ?_⟩
    apply Units.ext
    exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (ξ.app (T i ⊓ T j))) _
  obtain ⟨L, _, d, _⟩ := descend ξ hξ T (cover T hx) M.obj e he lift
  exact ⟨L, ⟨ObjectProperty.isoMk _ d⟩⟩

lemma mono_inclusion : Mono (inclusion ξ) where
  right_cancellation {A} f g h := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro a
    apply Additive.toMul.injective
    apply Units.ext
    apply hξ U.unop
    exact congrArg (fun k => ((k.hom.app U a).toMul).val) h

omit hξ
open CategoryTheory.Limits Langlands.SchemeModule

abbrev Q := cokernel (inclusion ξ)
abbrev proj {U : Y.Opens} (v : Γ(Z, ξ ⁻¹ᵁ U)ˣ) :=
  (cokernel.π (inclusion ξ)).hom.app (op U) (Additive.ofMul v)
abbrev res (s : Sections ξ) (V : Y.Opens) :=
  (Q ξ).obj.map (homOfLE (show V ≤ ⊤ from le_top)).op s
abbrev ur {U V : Z.Opens} (h : V ≤ U) := Units.map (Z.presheaf.map (homOfLE h).op).hom.toMonoidHom

lemma proj_mul {U : Y.Opens} (v w : Γ(Z, ξ ⁻¹ᵁ U)ˣ) :
    proj ξ (U := U) (v * w) = proj ξ v + proj ξ w :=
  map_add ((cokernel.π (inclusion ξ)).hom.app (op U)).hom (Additive.ofMul v) (Additive.ofMul w)

lemma proj_res {U V : Y.Opens} (h : V ≤ U) (v : Γ(Z, ξ ⁻¹ᵁ U)ˣ) :
    proj ξ (U := V) (ur (ξ.preimage_mono h) v) =
      (Q ξ).obj.map (homOfLE h).op (proj ξ v) :=
  ConcreteCategory.congr_hom ((cokernel.π (inclusion ξ)).hom.naturality (homOfLE h).op)
    (Additive.ofMul v)

lemma proj_up {U : Y.Opens} (a : Γ(Y, U)ˣ) : proj ξ (U := U) (up ξ a) = 0 :=
  congrArg (fun k => k.hom.app (op U) (Additive.ofMul a)) (cokernel.condition (inclusion ξ))

include hξ in
lemma lift_ratio {U : Y.Opens} {v w : Γ(Z, ξ ⁻¹ᵁ U)ˣ} (h : proj ξ (U := U) v = proj ξ w) :
    ∃ a : Γ(Y, U)ˣ, up ξ a = v * w⁻¹ := by
  have h0 : proj ξ (U := U) (v * w⁻¹) = 0 := by
    rw [proj_mul, h, ← proj_mul, mul_inv_cancel]
    exact map_zero ((cokernel.π (inclusion ξ)).hom.app (op U)).hom
  obtain ⟨a, ha⟩ := TopCat.Sheaf.sections_exact_of_left_exact
    (ShortComplex.cokernelSequence_exact (inclusion ξ)) (mono_inclusion ξ hξ)
    (U := U) (Additive.ofMul (v * w⁻¹)) h0
  exact ⟨a.toMul, congrArg Additive.toMul ha⟩

lemma lift_local (s : Sections ξ) (x : Y) :
    ∃ U : Y.Opens, x ∈ U ∧ ∃ v : Γ(Z, ξ ⁻¹ᵁ U)ˣ, proj ξ v = res ξ s U := by
  have h := (TopCat.Sheaf.isLocallySurjective_iff_epi (cokernel.π (inclusion ξ))).mpr inferInstance
  obtain ⟨V, _, ⟨a, ha⟩, hx⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).mp h ⊤ s x trivial
  exact ⟨V, hx, a.toMul, ha⟩

lemma proj_shrink {U V : Y.Opens} (h : V ≤ U) {v : Γ(Z, ξ ⁻¹ᵁ U)ˣ} {s : Sections ξ}
    (e : proj ξ (U := U) v = res ξ s U) :
    proj ξ (U := V) (ur (ξ.preimage_mono h) v) = res ξ s V := by
  rw [proj_res ξ h, e]
  unfold res
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

variable {ξ}

lemma frame_inj {P : Y.Modules} {U : Y.Opens} {e : Γ(P, U)} (he : IsFrameOn e U)
    {a b : Γ(Y,U)} (h : a • e = b • e) : a = b := by
  apply (he le_rfl le_rfl).1
  change a • _ = b • _
  rw [mres_self, h]

lemma ratio {P : Y.Modules} {U : Y.Opens} {e d : Γ(P, U)} (he : IsFrameOn e U)
    (hd : IsFrameOn d U) : ∃ a : Γ(Y,U)ˣ, (a : Γ(Y,U)) • e = d := by
  refine ⟨⟨_, _, frameCoeff_mul_frameCoeff he hd le_rfl le_rfl,
    frameCoeff_mul_frameCoeff hd he le_rfl le_rfl⟩, ?_⟩
  change frameCoeff he le_rfl _ • e = d
  simpa only [mres_self] using (frameCoeff_smul_frame he le_rfl d)

abbrev frame (L : RigidifiedLineBundle ξ) (U : Z.Opens) :=
  L.obj.rigidification.hom.app U (1 : Γ(Z,U))

lemma frame_is (L : RigidifiedLineBundle ξ) (U : Z.Opens) : IsFrameOn (frame L U) U :=
  (isFrameOn_unitSection (U := U) U).map_iso L.obj.rigidification

lemma frame_res (L : RigidifiedLineBundle ξ) {U V : Z.Opens} (h : V ≤ U) :
    ((Scheme.Modules.pullback ξ).obj L.obj.carrier).presheaf.map (homOfLE h).op
      (frame L U) = frame L V := by
  unfold frame
  rw [← app_presheaf_map]
  exact congrArg (L.obj.rigidification.hom.app V) (map_one (Z.presheaf.map (homOfLE h).op).hom)

/-- A representative records the specified frame as a multiple of a pulled-back frame. -/
def Represents (L : RigidifiedLineBundle ξ) {U : Y.Opens} (v : Γ(Z, ξ ⁻¹ᵁ U)ˣ) : Prop :=
  ∃ e : Γ(L.obj.carrier,U), IsFrameOn e U ∧
    (v : Γ(Z, ξ ⁻¹ᵁ U)) • pullbackLocalSection ξ e = frame L (ξ ⁻¹ᵁ U)

lemma Represents.shrink {L : RigidifiedLineBundle ξ} {U V : Y.Opens} {v : Γ(Z, ξ ⁻¹ᵁ U)ˣ}
    (hv : Represents L (U := U) v) (h : V ≤ U) :
    Represents L (U := V) (ur (ξ.preimage_mono h) v) := by
  obtain ⟨e, he, hv⟩ := hv
  refine ⟨_, (he.map (homOfLE h)).mono h, ?_⟩
  have eq := congrArg (fun x => ((Scheme.Modules.pullback ξ).obj L.obj.carrier).presheaf.map
    (homOfLE (ξ.preimage_mono h)).op x) hv
  rw [Scheme.Modules.map_smul, map_homOfLE_pullbackLocalSection, frame_res] at eq
  exact eq

lemma Represents.eq {L : RigidifiedLineBundle ξ} {U : Y.Opens} {v w : Γ(Z, ξ ⁻¹ᵁ U)ˣ}
    (hv : Represents L (U := U) v) (hw : Represents L (U := U) w) : proj ξ v = proj ξ w := by
  obtain ⟨e, he, ev⟩ := hv
  obtain ⟨d, hd, ew⟩ := hw
  obtain ⟨a, rfl⟩ := ratio he hd
  rw [pullbackLocalSection_smul, smul_smul] at ew
  have hh : v = w * up ξ a := Units.ext (frame_inj (he.pullbackLocalSection ξ) (ev.trans ew.symm))
  rw [hh, proj_mul, proj_up, add_zero]

lemma rep_local (L : RigidifiedLineBundle ξ) (x : Y) :
    ∃ U : Y.Opens, x ∈ U ∧ ∃ v : Γ(Z, ξ ⁻¹ᵁ U)ˣ, Represents L (U := U) v := by
  obtain ⟨U, hx, ⟨d⟩⟩ := L.property x
  obtain ⟨e, he⟩ := exists_isFrameOn_of_pullback_iso_unit U
    (((restrictFunctorIsoPullback U.ι).app L.obj.carrier).symm ≪≫ d)
  obtain ⟨v, hv⟩ := ratio (he.pullbackLocalSection ξ) (frame_is L _)
  exact ⟨U, hx, v, e, he, hv⟩

/-- All local representatives project to this section. -/
def Matches (L : RigidifiedLineBundle ξ) (s : Sections ξ) : Prop :=
  ∀ (U : Y.Opens) (v : Γ(Z, ξ ⁻¹ᵁ U)ˣ), Represents L (U := U) v → proj ξ v = res ξ s U

lemma matches_exists (L : RigidifiedLineBundle ξ) : ∃ s, Matches L s := by
  choose T hx v hv using rep_local L
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' (Q ξ) T ⊤ (fun _ => homOfLE le_top)
    (cover T hx).ge (fun i => proj ξ (v i)) (by
      intro i j
      exact (proj_res ξ inf_le_left (v i)).symm.trans
        (((hv i).shrink inf_le_left).eq ((hv j).shrink inf_le_right) |>.trans
          (proj_res ξ inf_le_right (v j))))
  refine ⟨s, fun U w hw => TopCat.Presheaf.IsSheaf.section_ext (Q ξ).property ?_⟩
  intro x hxU
  refine ⟨U ⊓ T x, inf_le_left, ⟨hxU, hx x⟩, ?_⟩
  rw [← proj_res ξ (show U ⊓ T x ≤ U from inf_le_left)]
  refine ((hw.shrink inf_le_left).eq ((hv x).shrink inf_le_right)).trans ?_
  rw [proj_shrink ξ inf_le_right (show proj ξ (v x) = res ξ s (T x) from (hs x).symm)]
  unfold res
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma ratio_eq {P : Y.Modules} {U : Y.Opens} {e d : Γ(P,U)} (he : IsFrameOn e U)
    (v w g : Γ(Y,U)ˣ) (h : (v : Γ(Y,U)) • e = (w : Γ(Y,U)) • d)
    (hg : d = (g : Γ(Y,U)) • e) : g = v * w⁻¹ := by
  rw [hg, smul_smul] at h
  have hv : v = w * g := Units.ext (frame_inj he h)
  rw [hv, mul_comm w g, mul_inv_cancel_right]

lemma transition_ratio {ι : Type u} (T : ι → Y.Opens) (L : RigidifiedLineBundle ξ)
    (e : ∀ i, Γ(L.obj.carrier, T i)) (he : ∀ i, IsFrameOn (e i) (T i))
    (v : ∀ i, Γ(Z, ξ ⁻¹ᵁ T i)ˣ)
    (hv : ∀ i, (v i : Γ(Z, ξ ⁻¹ᵁ T i)) • pullbackLocalSection ξ (e i) = frame L (ξ ⁻¹ᵁ T i))
    (i j : ι) : up ξ (frameCocycle e he i j) =
      ur (ξ.preimage_mono (show T i ⊓ T j ≤ T i from inf_le_left)) (v i) *
      (ur (ξ.preimage_mono (show T i ⊓ T j ≤ T j from inf_le_right)) (v j))⁻¹ := by
  have aux (k : ι) (h : T i ⊓ T j ≤ T k) :
      (ur (ξ.preimage_mono h) (v k) : Γ(Z, ξ ⁻¹ᵁ (T i ⊓ T j))) •
        pullbackLocalSection ξ (L.obj.carrier.presheaf.map (homOfLE h).op (e k)) =
        frame L (ξ ⁻¹ᵁ (T i ⊓ T j)) := by
    have eq := congrArg (fun m => ((Scheme.Modules.pullback ξ).obj L.obj.carrier).presheaf.map
      (homOfLE (ξ.preimage_mono h)).op m) (hv k)
    rw [Scheme.Modules.map_smul, map_homOfLE_pullbackLocalSection, frame_res] at eq
    exact eq
  refine ratio_eq (((he i).map (homOfLE (inf_le_left : T i ⊓ T j ≤ T i))).mono
    inf_le_left |>.pullbackLocalSection ξ) _ _ _
    ((aux i inf_le_left).trans (aux j inf_le_right).symm) ?_
  rw [isTransition_frameCocycle he i j, pullbackLocalSection_smul]
  rfl

lemma common_frame {M : RigidifiedLineBundle ξ} {U : Y.Opens} {v w : Γ(Z, ξ ⁻¹ᵁ U)ˣ}
    (hw : Represents M (U := U) w) (h : proj ξ (U := U) v = proj ξ w)
    (hinj : ∀ V, Function.Injective (ξ.app V)) : Represents M (U := U) v := by
  obtain ⟨a, ha⟩ := lift_ratio ξ hinj h.symm
  obtain ⟨e, he, ew⟩ := hw
  refine ⟨_, DualNumberThickening.isFrameOn_smul_unit e he a, ?_⟩
  rw [pullbackLocalSection_smul, smul_smul, ← ew]
  have hh : v * up ξ a = w := by rw [ha, mul_comm, inv_mul_cancel_right]
  exact congrArg (fun b : Γ(Z, ξ ⁻¹ᵁ U)ˣ => (b : Γ(Z, ξ ⁻¹ᵁ U)) • pullbackLocalSection ξ e) hh

lemma mapped_frame {L M : RigidifiedLineBundle ξ} (φ : L ⟶ M) (V : Z.Opens) :
    ((Scheme.Modules.pullback ξ).map φ.hom.val).app V (frame L V) = frame M V :=
  congrArg (fun k => k.app V (1 : Γ(Z,V))) φ.hom.property

lemma Represents.map {L M : RigidifiedLineBundle ξ} {U : Y.Opens} {v : Γ(Z, ξ ⁻¹ᵁ U)ˣ}
    (hv : Represents L (U := U) v) (φ : L ≅ M) : Represents M (U := U) v := by
  obtain ⟨e, he, ev⟩ := hv
  let d : L.obj.carrier ≅ M.obj.carrier :=
    (RigidifiedModule.forget ξ).mapIso ((RigidifiedLineBundle.forgetToRigidified ξ).mapIso φ)
  refine ⟨d.hom.app _ e, he.map_iso d, ?_⟩
  rw [pullbackLocalSection_app, ← Scheme.Modules.Hom.app_smul, ev]
  exact mapped_frame φ.hom _

lemma pull_inj {M : Y.Modules} {U : Y.Opens} {s : Γ(M,U)} (hs : IsFrameOn s U)
    (hinj : ∀ V, Function.Injective (ξ.app V)) :
    Function.Injective (pullbackLocalSection ξ (L := M) (U := U)) := by
  intro x y h
  obtain ⟨a, rfl⟩ := (hs le_rfl le_rfl).2 x
  obtain ⟨b, rfl⟩ := (hs le_rfl le_rfl).2 y
  change pullbackLocalSection ξ (a • _) = pullbackLocalSection ξ (b • _) at h
  rw [mres_self, pullbackLocalSection_smul, pullbackLocalSection_smul] at h
  rw [hinj U (frame_inj (hs.pullbackLocalSection ξ) h)]

/-- A morphism of framed lines is determined by its compatibility with the frames. -/
theorem thin (ξ : Z ⟶ Y) (hinj : ∀ V, Function.Injective (ξ.app V))
    (L M : RigidifiedLineBundle ξ) : Subsingleton (L ⟶ M) := by
  constructor
  intro φ ψ
  have h : (Scheme.Modules.pullback ξ).map φ.hom.val = (Scheme.Modules.pullback ξ).map ψ.hom.val :=
    (cancel_epi L.obj.rigidification.hom).mp (φ.hom.property.trans ψ.hom.property.symm)
  apply ObjectProperty.hom_ext
  apply Subtype.ext
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext s
  apply TopCat.Presheaf.IsSheaf.section_ext M.obj.carrier.isSheaf
  intro x hx
  obtain ⟨V, hxV, _, e, he, -⟩ := rep_local M x
  refine ⟨U ⊓ V, inf_le_left, ⟨hx, hxV⟩, ?_⟩
  apply pull_inj ((he.map (homOfLE (inf_le_right : U ⊓ V ≤ V))).mono inf_le_right) hinj
  change pullbackLocalSection ξ (M.obj.carrier.presheaf.map _ (φ.hom.val.app U s)) =
    pullbackLocalSection ξ (M.obj.carrier.presheaf.map _ (ψ.hom.val.app U s))
  rw [← app_presheaf_map, ← app_presheaf_map, pullbackLocalSection_app, pullbackLocalSection_app, h]

lemma unit_ext {P : Z.Modules} {φ ψ : structureModule Z ⟶ P}
    (h : φ.app ⊤ (1 : Γ(Z,⊤)) = ψ.app ⊤ (1 : Γ(Z,⊤))) : φ = ψ :=
  (sectionHomEquiv P).symm.injective h

lemma matches_iso (hinj : ∀ V, Function.Injective (ξ.app V)) {L M : RigidifiedLineBundle ξ}
    {s : Sections ξ} (hl : Matches L s) (hm : Matches M s) : Nonempty (L ≅ M) := by
  have loc (x : Y) : ∃ U : Y.Opens, x ∈ U ∧ ∃ v : Γ(Z, ξ ⁻¹ᵁ U)ˣ,
      Represents L (U := U) v ∧ Represents M (U := U) v := by
    obtain ⟨A, hx, v, hv⟩ := rep_local L x
    obtain ⟨B, hy, w, hw⟩ := rep_local M x
    have hv' := hv.shrink (show A ⊓ B ≤ A from inf_le_left)
    have hw' := hw.shrink (show A ⊓ B ≤ B from inf_le_right)
    exact ⟨A ⊓ B, ⟨hx, hy⟩, _, hv', common_frame hw'
      ((hl _ _ hv').trans (hm _ _ hw').symm) hinj⟩
  choose T hx v hv hw using loc
  choose e he ev using hv
  choose d hd dv using hw
  have eq : frameCocycle e he = frameCocycle d hd := by
    funext i j
    apply Units.ext
    apply hinj (T i ⊓ T j)
    exact congrArg Units.val ((transition_ratio T L e he v ev i j).trans
      (transition_ratio T M d hd v dv i j).symm)
  have ht : IsTransition d (frameCocycle e he) := eq.symm ▸ isTransition_frameCocycle hd
  have hT := cover T hx
  let φ := frameIso he (isTransition_frameCocycle he) hT ≪≫ (frameIso hd ht hT).symm
  have hφ (i : Y) : φ.hom.app (T i) (e i) = d i := by
    have hc := isCocycle_of_isTransition he (isTransition_frameCocycle he)
    change (frameIso hd ht hT).inv.app _
      ((frameIso he (isTransition_frameCocycle he) hT).hom.app _ (e i)) = _
    rw [show (frameIso he (isTransition_frameCocycle he) hT).hom.app _ (e i) =
      genSec _ hc i le_rfl from toGlued_app_frame_self he (isTransition_frameCocycle he) hc i,
      frameIso_inv_app_genSec, mres_self]
  refine ⟨RigidifiedLineBundle.isoMk φ (unit_ext ?_)⟩
  change ((Scheme.Modules.pullback ξ).map φ.hom).app ⊤ (frame L ⊤) = frame M ⊤
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, ((Scheme.Modules.pullback ξ).obj M.obj.carrier).isSheaf⟩
    (fun i => ξ ⁻¹ᵁ T i) ⊤ (fun _ => homOfLE le_top) (ξ.iSup_preimage_eq_top hT).ge _ _ ?_
  intro i
  change ((Scheme.Modules.pullback ξ).obj M.obj.carrier).presheaf.map _
    (((Scheme.Modules.pullback ξ).map φ.hom).app ⊤ (frame L ⊤)) =
    ((Scheme.Modules.pullback ξ).obj M.obj.carrier).presheaf.map _ (frame M ⊤)
  rw [← app_presheaf_map, frame_res, frame_res, ← ev, Scheme.Modules.Hom.app_smul,
    ← pullbackLocalSection_app, hφ, dv]
lemma iso_sections {L M : RigidifiedLineBundle ξ} {s t : Sections ξ} (hl : Matches L s)
    (hm : Matches M t) (φ : L ≅ M) : s = t := by
  refine TopCat.Presheaf.IsSheaf.section_ext (Q ξ).property ?_
  intro x _
  obtain ⟨U, hx, v, hv⟩ := rep_local L x
  exact ⟨U, le_top, hx, (hl _ _ hv).symm.trans (hm _ _ (hv.map φ))⟩

/-- Lift a section locally and descend the inverse lifts as frames of the structure module. -/
lemma surj (hinj : ∀ V, Function.Injective (ξ.app V))
    (c : RigidifiedLineBundle ξ → Sections ξ) (hc : ∀ L, Matches L (c L)) :
    Function.Surjective c := by
  intro s
  choose T hx v hv using lift_local ξ s
  let P := structureModule Z
  let e : ∀ i, Γ(P, ξ ⁻¹ᵁ T i) := fun i =>
    ((v i)⁻¹ : Γ(Z, ξ ⁻¹ᵁ T i)ˣ).val • unitSection (ξ ⁻¹ᵁ T i)
  have he (i) : IsFrameOn (e i) (ξ ⁻¹ᵁ T i) :=
    DualNumberThickening.isFrameOn_smul_unit _ (isFrameOn_unitSection _) (v i)⁻¹
  have ev (i) : (v i : Γ(Z, ξ ⁻¹ᵁ T i)) • e i = unitSection (ξ ⁻¹ᵁ T i) := by
    unfold e
    rw [smul_smul, Units.mul_inv, one_smul]
  have lift (i j) : ∃ a : Γ(Y, T i ⊓ T j)ˣ, up ξ a = frameCocycle e he i j := by
    have aux (k) (h : T i ⊓ T j ≤ T k) :
        (ur (ξ.preimage_mono h) (v k) : Γ(Z, ξ ⁻¹ᵁ (T i ⊓ T j))) •
          P.presheaf.map (homOfLE (ξ.preimage_mono h)).op (e k) =
          unitSection (ξ ⁻¹ᵁ (T i ⊓ T j)) := by
      have eq := congrArg (fun m => P.presheaf.map (homOfLE (ξ.preimage_mono h)).op m) (ev k)
      rw [Scheme.Modules.map_smul] at eq
      exact eq.trans (map_unitSection (homOfLE (ξ.preimage_mono h)))
    obtain ⟨a, ha⟩ := lift_ratio ξ hinj
      ((proj_shrink ξ (show T i ⊓ T j ≤ T i from inf_le_left) (hv i)).trans
        (proj_shrink ξ inf_le_right (hv j)).symm)
    exact ⟨a, ha.trans (ratio_eq (((he i).map (homOfLE (ξ.preimage_mono
      (show T i ⊓ T j ≤ T i from inf_le_left)))).mono (ξ.preimage_mono inf_le_left)) _ _ _
      ((aux i inf_le_left).trans (aux j inf_le_right).symm) (isTransition_frameCocycle he i j)).symm⟩
  obtain ⟨L, d, φ, hd, hφ⟩ := descend ξ hinj T (cover T hx) P e he lift
  let M := RigidifiedLineBundle.ofLineBundle L φ.symm
  refine ⟨M, TopCat.Presheaf.IsSheaf.section_ext (Q ξ).property ?_⟩
  intro i _
  refine ⟨T i, le_top, hx i, Eq.trans (Eq.symm (hc M _ (v i) ⟨d i, hd i, ?_⟩)) (hv i)⟩
  change _ = φ.inv.app _ (unitSection _)
  rw [← ev, Scheme.Modules.Hom.app_smul, ← hφ]
  exact congrArg (fun m => (v i : Γ(Z, ξ ⁻¹ᵁ T i)) • m)
    (congrArg (fun f => f.app _ (pullbackLocalSection ξ (d i))) φ.hom_inv_id.symm)

open Langlands.Scheme.Modules

lemma iso_section {M : Y.Modules} {s : Γ(M, ⊤)} (hs : IsFrameOn s ⊤) :
    IsIso (sectionHom M s) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro U
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (fun a : Γ(Y,U) => (sectionHom M s).app U a)
  simp only [LineBundleDescent.sectionHom_app]
  exact hs le_top le_top

lemma square_frame {Y' Z' : Scheme.{u}} (ξ' : Z' ⟶ Y') (a : Y' ⟶ Y) (b : Z' ⟶ Z)
    (comm : ξ' ≫ a = b ≫ ξ) (M : Y.Modules) (U : Y.Opens)
    (h : ⊤ ≤ a ⁻¹ᵁ U) (k : ⊤ ≤ b ⁻¹ᵁ (ξ ⁻¹ᵁ U)) (e : Γ(M,U)) :
    ((RigidifiedModule.squarePullbackIso a b comm).hom.app M).app ⊤
      (sectionPullbackLE b ((Scheme.Modules.pullback ξ).obj M) k (pullbackLocalSection ξ e)) =
      sectionPullbackLE ξ' ((Scheme.Modules.pullback a).obj M) (le_refl (ξ' ⁻¹ᵁ ⊤))
        (sectionPullbackLE a M h e) := by
  have h1 : ⊤ ≤ (b ≫ ξ) ⁻¹ᵁ U := k
  have h2 : ⊤ ≤ (ξ' ≫ a) ⁻¹ᵁ U := fun _ hx => h hx
  have h0 : pullbackLocalSection ξ e = sectionPullbackLE ξ M (le_refl (ξ ⁻¹ᵁ U)) e :=
    (sectionPullbackLE_self ξ M U e).symm
  rw [h0]
  simp only [RigidifiedModule.squarePullbackIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  erw [pullbackComp_hom_sectionPullbackLE b ξ M le_rfl k h1,
    pullbackCongr_hom_sectionPullbackLE comm.symm M h1 h2,
    pullbackComp_inv_sectionPullbackLE ξ' a M h (le_refl (ξ' ⁻¹ᵁ ⊤)) h2]

lemma withUnit_frame (ξ : Z ⟶ Y) (v : Γ(Z,⊤)ˣ) :
    frame (withUnit ξ v) ⊤ = (v : Γ(Z,⊤)) •
      sectionPullbackLE ξ (structureModule Y) (show ⊤ ≤ ξ ⁻¹ᵁ ⊤ from le_rfl) (1 : Γ(Y,⊤)) := by
  change (Langlands.Scheme.Modules.pullbackUnitIso ξ).inv.app ⊤ ((unitAut (structureModule Z) v).asIso.hom.app ⊤
    (1 : Γ(Z,⊤))) = _
  have h : restrictScalar ⊤ (v : Γ(Z,⊤)) = (v : Γ(Z,⊤)) := res_self _ _
  erw [unitAut_hom_app, h, Scheme.Modules.Hom.app_smul, sectionPullbackLE_self,
    sectionPullback_unit_one]

lemma restrict_frame (L : RigidifiedLineBundle ξ) (U : Y.Opens)
    (k : ⊤ ≤ (ξ ⁻¹ᵁ U).ι ⁻¹ᵁ (ξ ⁻¹ᵁ U)) :
    frame ((RigidifiedLineBundle.pullback U.ι (ξ ⁻¹ᵁ U).ι (morphismRestrict_ι ξ U)).obj L) ⊤ =
      ((RigidifiedModule.squarePullbackIso U.ι (ξ ⁻¹ᵁ U).ι (morphismRestrict_ι ξ U)).hom.app
        L.obj.carrier).app ⊤ (sectionPullbackLE (ξ ⁻¹ᵁ U).ι
          ((Scheme.Modules.pullback ξ).obj L.obj.carrier) k (frame L (ξ ⁻¹ᵁ U))) := by
  let b := (ξ ⁻¹ᵁ U).ι
  apply congrArg (((RigidifiedModule.squarePullbackIso U.ι b (morphismRestrict_ι ξ U)).hom.app
    L.obj.carrier).app ⊤)
  change ((Scheme.Modules.pullback b).map L.obj.rigidification.hom).app ⊤
    ((Langlands.Scheme.Modules.pullbackUnitIso b).inv.app ⊤ (1 : Γ((ξ ⁻¹ᵁ U).toScheme,⊤))) = _
  rw [← sectionPullback_unit_one, ← sectionPullbackLE_self, pullback_map_app_sectionPullbackLE,
    ← frame_res L (show ξ ⁻¹ᵁ U ≤ ⊤ from le_top), sectionPullbackLE_restrict]

/-- Over the open subscheme the representative gives the scalar in `withUnit`. -/
lemma Represents.local_iso {L : RigidifiedLineBundle ξ} {U : Y.Opens} {v : Γ(Z, ξ ⁻¹ᵁ U)ˣ}
    (hv : Represents L (U := U) v) :
    Nonempty ((RigidifiedLineBundle.pullback U.ι (ξ ⁻¹ᵁ U).ι (morphismRestrict_ι ξ U)).obj L ≅
      withUnit (ξ ∣_ U) (Units.map (ξ ⁻¹ᵁ U).topIso.inv.hom.toMonoidHom v)) := by
  obtain ⟨e, he, ev⟩ := hv
  have h : ⊤ ≤ U.ι ⁻¹ᵁ U := U.ι_preimage_self.ge
  have k : ⊤ ≤ (ξ ⁻¹ᵁ U).ι ⁻¹ᵁ (ξ ⁻¹ᵁ U) := (ξ ⁻¹ᵁ U).ι_preimage_self.ge
  let s := sectionPullbackLE U.ι L.obj.carrier h e
  have hs : IsFrameOn s ⊤ := ((he.pullbackLocalSection U.ι).map (homOfLE h)).mono h
  have : IsIso (sectionHom ((Scheme.Modules.pullback U.ι).obj L.obj.carrier) s) := iso_section hs
  let w := Units.map (ξ ⁻¹ᵁ U).topIso.inv.hom.toMonoidHom v
  refine ⟨Iso.symm (RigidifiedLineBundle.isoMk
    (asIso (sectionHom ((Scheme.Modules.pullback U.ι).obj L.obj.carrier) s)) (unit_ext ?_))⟩
  change ((Scheme.Modules.pullback (ξ ∣_ U)).map
    (sectionHom ((Scheme.Modules.pullback U.ι).obj L.obj.carrier) s)).app ⊤
    (frame (withUnit (ξ ∣_ U) w) ⊤) =
    frame ((RigidifiedLineBundle.pullback U.ι (ξ ⁻¹ᵁ U).ι (morphismRestrict_ι ξ U)).obj L) ⊤
  erw [withUnit_frame, Scheme.Modules.Hom.app_smul, pullback_map_app_sectionPullbackLE,
    sectionHom_app_one, mres_self, restrict_frame L U k, ← ev, sectionPullbackLE_smul,
    Scheme.Modules.Hom.app_smul, square_frame (ξ ∣_ U) U.ι (ξ ⁻¹ᵁ U).ι
      (morphismRestrict_ι ξ U) _ U h k]
  rw [Scheme.Opens.ι_appLE]
  rfl

lemma describes {L : RigidifiedLineBundle ξ} {s : Sections ξ} (hl : Matches L s) :
    Describes ξ L s := by
  intro x
  obtain ⟨U, hx, v, hv⟩ := rep_local L x
  exact ⟨U, hx, v, hl _ v hv, hv.local_iso⟩

open Modules.BiCech
open scoped TensorProduct

lemma map_tsec {A B A' B' : Y.Modules} (f : A ⟶ A') (g : B ⟶ B') {U : Y.Opens}
    (a : Γ(A,U)) (b : Γ(B,U)) :
    (tensorMap f g).app U (tsec a b) = tsec (f.app U a) (g.app U b) := by
  have h := congrArg (fun m => (m.app (op U)).hom
    ((a : A.val.obj (op U)) ⊗ₜ[Y.presheaf.obj (op U)] (b : B.val.obj (op U))))
    (tensorSheafifyUnit_naturality f g)
  exact h.symm

lemma push_tsec (ξ : Z ⟶ Y) (P R : Z.Modules) {U : Y.Opens}
    (a : Γ((Scheme.Modules.pushforward ξ).obj P,U))
    (b : Γ((Scheme.Modules.pushforward ξ).obj R,U)) :
    (pushforwardTensorApp ξ P R).app U (tsec a b) =
      tsec (A := P) (B := R) (W := ξ ⁻¹ᵁ U) a b := by
  have h := tensorHomEquiv_pushforwardTensorApp ξ P R
  rw [show tensorHomEquiv _ _ _ (pushforwardTensorApp ξ P R) =
    tensorSheafifyUnit _ _ ≫ (pushforwardTensorApp ξ P R).val from
    (sheafifyAdjunction Y).homEquiv_unit _ _ _] at h
  exact congrArg (fun m => (m.app (op U)).hom
    (a ⊗ₜ[Y.presheaf.obj (op U)] b)) h

/-- The pullback comparison takes pure tensors of local sections to pure tensors. -/
lemma pull_tsec (ξ : Z ⟶ Y) {A B : Y.Modules} {U : Y.Opens} (a : Γ(A,U)) (b : Γ(B,U)) :
    (pullbackTensorComparisonApp ξ A B).app (ξ ⁻¹ᵁ U) (pullbackLocalSection ξ (tsec a b)) =
      tsec (pullbackLocalSection ξ a) (pullbackLocalSection ξ b) := by
  erw [app_pullbackLocalSection, homEquiv_pullbackTensorComparisonApp,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, map_tsec]
  exact push_tsec ξ ((Scheme.Modules.pullback ξ).obj A) ((Scheme.Modules.pullback ξ).obj B)
    (U := U) _ _

lemma tensor_frame (L M : RigidifiedLineBundle ξ) (V : Z.Opens) :
    (pullbackTensorComparisonApp ξ L.obj.carrier M.obj.carrier).app V
      (frame (tensor L M) V) = tsec (frame L V) (frame M V) := by
  have h := congrArg (fun f => f.app V (1 : Γ(Z,V)))
    (RigidifiedModule.tensorObj_rigidification_comp
      (@Langlands.Scheme.Modules.pullbackTensorComparisonIsIso.{u}) L.obj M.obj)
  refine h.trans ?_
  have hu : (tensorLeftUnitor (structureModule Z)).inv.app V (1 : Γ(Z,V)) =
      tsec (unitSection V) (unitSection V) := tensorLeftUnitor_inv_app_one V
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hu, map_tsec]
  rfl

lemma Represents.mul {L M : RigidifiedLineBundle ξ} {U : Y.Opens} {v w : Γ(Z, ξ ⁻¹ᵁ U)ˣ}
    (hv : Represents L (U := U) v) (hw : Represents M (U := U) w) :
    Represents (tensor L M) (U := U) (v * w) := by
  obtain ⟨e, he, ev⟩ := hv
  obtain ⟨d, hd, dw⟩ := hw
  refine ⟨tsec e d, isFrameOn_tsec he hd, ?_⟩
  let := pullbackTensorComparisonIsIso ξ
  let φ := (asIso (pullbackTensorComparison ξ)).app (L.obj.carrier,M.obj.carrier)
  have inj := (ConcreteCategory.isIso_iff_bijective (φ.hom.app (ξ ⁻¹ᵁ U))).mp
    (Scheme.Modules.Hom.isIso_iff_isIso_app.mp (inferInstanceAs (IsIso φ.hom)) _)
  apply inj.1
  change (pullbackTensorComparisonApp ξ L.obj.carrier M.obj.carrier).app _
    ((v * w : Γ(Z, ξ ⁻¹ᵁ U)ˣ).val • pullbackLocalSection ξ (tsec e d)) =
    (pullbackTensorComparisonApp ξ L.obj.carrier M.obj.carrier).app _ (frame (tensor L M) _)
  rw [Scheme.Modules.Hom.app_smul, pull_tsec, tensor_frame, ← ev, ← dw, tsec_smul,
    tsec_smul_right, smul_smul, Units.val_mul]

lemma matches_mul {L M : RigidifiedLineBundle ξ} {s t r : Sections ξ} (hs : Matches L s)
    (ht : Matches M t) (hr : Matches (tensor L M) r) : r = s + t := by
  refine TopCat.Presheaf.IsSheaf.section_ext (Q ξ).property ?_
  intro x _
  obtain ⟨A, ha, v, hv⟩ := rep_local L x
  obtain ⟨B, hb, w, hw⟩ := rep_local M x
  have hv' := hv.shrink (show A ⊓ B ≤ A from inf_le_left)
  have hw' := hw.shrink (show A ⊓ B ≤ B from inf_le_right)
  refine ⟨A ⊓ B, le_top, ⟨ha,hb⟩, (hr _ _ (hv'.mul hw')).symm.trans ?_⟩
  rw [proj_mul, hs _ _ hv', ht _ _ hw']
  exact (map_add ((Q ξ).obj.map (homOfLE (show A ⊓ B ≤ ⊤ from le_top)).op).hom s t).symm

/-- Quotient sections classify framed lines up to isomorphism, compatibly with tensor product. -/
theorem classification (ξ : Z ⟶ Y) (hξ : ∀ U, Function.Injective (ξ.app U)) :
    ∃ c : RigidifiedLineBundle ξ → Sections ξ,
      (∀ L, Describes ξ L (c L)) ∧ Function.Surjective c ∧
      (∀ L M, c L = c M ↔ Nonempty (L ≅ M)) ∧
      (∀ L M, c (tensor L M) = c L + c M) := by
  choose c hc using matches_exists (ξ := ξ)
  refine ⟨c, fun L => describes (hc L), surj hξ c hc, fun L M => ⟨?_, ?_⟩,
    fun L M => matches_mul (hc L) (hc M) (hc _)⟩
  · intro h
    exact matches_iso hξ (hc L) (h.symm ▸ hc M : Matches M (c L))
  · rintro ⟨φ⟩
    exact iso_sections (hc L) (hc M) φ

end Langlands.AlgebraicGeometry.NormalizationUnits

namespace Langlands.AlgebraicGeometry
open NormalizationUnits

/-- The units, Picard pullback and framed line assertions for normalization of a curve. -/
theorem normalizationUnits : NormalizationUnitsStatement.{u} := by
  intro k _ _ Y Z y hy _ hdim ξ h
  have := hy.isProper
  have : AlgebraicGeometry.IsNoetherian Y :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian y
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace y }
  have : IsFinite ξ := h.1
  have := dominant_of_curve ξ h
  have := IsSchemeTheoreticallyDominant.of_isDominant ξ
  exact ⟨mono_inclusion ξ ξ.app_injective, essential ξ ξ.app_injective hdim h,
    classification ξ ξ.app_injective⟩

end Langlands.AlgebraicGeometry
