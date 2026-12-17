import Langlands.Geometry.Perverse.TensorWeights
import Langlands.Geometry.Perverse.WeilTensorProof
import Langlands.Geometry.Perverse.CohomologyWeightsProof
import Langlands.Geometry.Perverse.LisseTensorWeightsProof
import WeilConjectures.DeligneLaumon.Reduction.FibreCohomology
import WeilConjectures.DeligneLaumon.Reduction.DirectImage
import WeilConjectures.DeligneLaumon.Reduction.RealSheaves
import WeilConjectures.WeilSheaf.SmoothLisseOpen
import WeilConjectures.WeilSheaf.CompactProjectionFormula

/-! # Tensor and internal Hom estimates for Weil complexes -/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry AlgebraicGeometry.WeilComplex
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  {ι : PadicAlgCl ℓ →+* ℂ} {v w : ℝ} {K M : WeilComplex k ℓ X} {F : WeilSheaf k ℓ X}

local instance (priority := 20000) : HasDerivedCategory.{u + 1} (ProEtaleWeilSheaf k ℓ X) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

set_option maxHeartbeats 1000000 in
open _root_.DerivedCategory in
/-- A uniform additive change in upper weight bounds extends from sheaves to complexes. -/
lemma mixed_map_add (Φ : WeilComplex k ℓ X ⥤ WeilComplex k ℓ X)
    [Φ.CommShift ℤ] [Φ.IsTriangulated] (c : ℝ)
    (hΦ : ∀ (t : ℝ) (G : WeilSheaf k ℓ X), G.IsMixedOfWeightsAtMost ι t →
      (Φ.obj (WeilSheaf.toComplex.obj G)).IsMixedOfWeightsAtMost ι (t + c))
    (hK : K.IsMixedOfWeightsAtMost ι w) : (Φ.obj K).IsMixedOfWeightsAtMost ι (w + c) := by
  let P := WeilComplex.objectProperty k ℓ X
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := K.property.1
  suffices aux : ∀ (n : ℕ) (L : WeilComplex k ℓ X), L.obj.IsGE a → L.obj.IsLE (a + n - 1) →
      L.IsMixedOfWeightsAtMost ι w → (Φ.obj L).IsMixedOfWeightsAtMost ι (w + c) from
    aux (b - a + 1).toNat K ha (TStructure.t.isLE_of_le _ b _ (by lia)) hK
  intro n
  induction n with
  | zero =>
    intro L _ hl _
    have : L.obj.IsLE (a - 1) := by simpa using hl
    have hz : IsZero L := IsZero.of_full_of_faithful_of_isZero P.ι _
      (TStructure.t.isZero L.obj (a - 1) a (by lia))
    exact isMixedOfWeightsAtMost_of_isZero (Φ.map_isZero hz) _
  | succ n ih =>
    intro L h₁ h₂ hL
    let d : ℤ := a + n
    obtain ⟨A, Z, f, g, h, ht, ha, hz, ha', hz'⟩ := exists_distTriang_truncLT L d
    let T := Triangle.mk f g h
    have := hz' _ h₂
    have : Z.obj.IsLE d := TStructure.t.isLE_of_le _ (a + ↑(n + 1) - 1) d (by unfold d; lia)
    refine IsMixedOfWeightsAtMost.of_distTriang (Φ.mapTriangle.obj T)
      (Φ.map_distinguished T ht) ?_ ?_
    · refine ih A (ha' a h₁) ha fun i ↦ ?_
      by_cases hi : i < d
      · have : IsIso ((homologyFunctor _ i).map f.hom) :=
          @isIso_homologyFunctor_map_mor₁_of_isLE_of_isGE _ _ _ _
            (P.ι.mapTriangle.obj T) ht d i hi ha hz
        exact (hL i).of_iso (ObjectProperty.isoMk _ (asIso ((homologyFunctor _ i).map f.hom)).symm)
      · exact WeilSheaf.isMixedOfWeightsAtMost_of_isZero
          ((isZero_homologySheaf_obj_iff i A).2 (isZero_of_isLE A.obj (d - 1) i (by lia))) _
    · obtain ⟨G, ⟨e⟩, ⟨eg⟩⟩ := exists_iso_singleComplex Z d
      have : IsIso ((homologyFunctor _ d).map g.hom) :=
        @isIso_homologyFunctor_map_mor₂_of_isLE_of_isGE _ _ _ _
          (P.ι.mapTriangle.obj T) ht d d le_rfl ha hz
      let e' := asIso ((homologyFunctor _ d).map g.hom)
      have hG : G.IsMixedOfWeightsAtMost ι (w + d) := (hL d).of_iso
        (ObjectProperty.isoMk _ (e' ≪≫ eg))
      let E := Φ.mapIso (e ≪≫ singleComplexIsoShift d G) ≪≫
        (Φ.commShiftIso (-d)).app (WeilSheaf.toComplex.obj G)
      refine (((hΦ _ G hG).shift (-d)).of_iso E.symm).mono_weight ?_
      push_cast
      linarith

variable [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]

lemma mixed_tensor_lisse (hF : F.IsLisse) (hp : F.IsPunctuallyPureOfWeight ι v)
    (hK : K.IsMixedOfWeightsAtMost ι w) :
    (weilTensor (WeilSheaf.toComplex.obj F) K).IsMixedOfWeightsAtMost ι (w + v) := by
  let A := WeilSheaf.toComplex.obj F
  obtain ⟨Φ, _, _, e⟩ := weilTensor_exact A
  have eq (B : WeilComplex k ℓ X) : Nonempty (Φ.obj B ≅ weilTensor A B) :=
    ⟨(e B).some ≪≫ (weilTensor_symmetry B A).some⟩
  refine (mixed_map_add Φ v ?_ hK).of_iso (eq K).some
  intro t G hG
  have h := (isMixedOfWeightsAtMost_toComplex_iff _).2 (mixed_tensorSheaf hF hp hG)
  exact h.of_iso ((eq _).some ≪≫ (weilTensor_sheaves F G hF).some).symm

private lemma mixed_tensor_piece {U : Scheme.{u}} [U.Over (Spec (.of k))]
    [LocallyOfFiniteType (U ↘ Spec (.of k))] [QuasiCompact (U ↘ Spec (.of k))]
    [IsSeparated (U ↘ Spec (.of k))] (f : U ⟶ X) [IsImmersion f] [QuasiCompact f]
    [f.IsOver (Spec (.of k))] (Φ : WeilComplex k ℓ X ⥤ WeilComplex k ℓ X)
    (e : ∀ B, Nonempty (Φ.obj B ≅ weilTensor B K))
    (h : (weilTensor (WeilSheaf.toComplex.obj ((WeilSheaf.upperStar f).obj F))
      ((upperStar f).obj K)).IsMixedOfWeightsAtMost ι w) :
    (Φ.obj ((derivedLowerShriek k ℓ f).obj
      ((upperStar f).obj (WeilSheaf.toComplex.obj F)))).IsMixedOfWeightsAtMost ι w := by
  let B := WeilSheaf.toComplex.obj ((WeilSheaf.upperStar f).obj F)
  obtain ⟨p⟩ := nonempty_nativeCompactProjectionLeft_iso (k₀ := k) (l := ℓ) f
  let R := derivedLowerShriek k ℓ f
  let E := Φ.mapIso (R.mapIso (upperStarToComplexIso f F)) ≪≫
    (e (R.obj B)).some ≪≫ p.app (B, K)
  exact (h.derivedLowerShriek f).of_iso E.symm

set_option maxHeartbeats 1000000 in
private lemma mixed_tensor_glue {U Z : Scheme.{u}} [U.Over (Spec (.of k))]
    [Z.Over (Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))]
    [QuasiCompact (U ↘ Spec (.of k))] [IsSeparated (U ↘ Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))] [QuasiCompact (Z ↘ Spec (.of k))]
    [IsSeparated (Z ↘ Spec (.of k))]
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of k))]
    (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hij : IsCompl (Set.range j.base) (Set.range i.base))
    (hu : (weilTensor (WeilSheaf.toComplex.obj ((WeilSheaf.upperStar j).obj F))
      ((upperStar j).obj K)).IsMixedOfWeightsAtMost ι w)
    (hz : (weilTensor (WeilSheaf.toComplex.obj ((WeilSheaf.upperStar i).obj F))
      ((upperStar i).obj K)).IsMixedOfWeightsAtMost ι w) :
    (weilTensor (WeilSheaf.toComplex.obj F) K).IsMixedOfWeightsAtMost ι w := by
  obtain ⟨Φ, _, _, e⟩ := weilTensor_exact K
  obtain ⟨T, ht, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := exists_distTriang_openClosed j i hij (WeilSheaf.toComplex.obj F)
  have hu' := mixed_tensor_piece j Φ e hu
  have hz' := mixed_tensor_piece i Φ e hz
  let E := c ≪≫ (derivedLowerShriekObjIsoDerivedLowerStar i _).symm
  exact (IsMixedOfWeightsAtMost.of_distTriang _ (Φ.map_distinguished T ht)
    (hu'.of_iso (Φ.mapIso a.symm)) (hz'.of_iso (Φ.mapIso E.symm))).of_iso
      (Φ.mapIso b ≪≫ (e _).some)

omit [Finite k] in
private lemma exists_complement_over (U : X.Opens) :
    ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of k))) (_ : AlgebraicGeometry.IsReduced Z)
      (_ : LocallyOfFiniteType (Z ↘ Spec (.of k))) (_ : QuasiCompact (Z ↘ Spec (.of k)))
      (_ : IsSeparated (Z ↘ Spec (.of k))) (i : Z ⟶ X) (_ : IsClosedImmersion i)
      (_ : i.IsOver (Spec (.of k))), IsCompl (Set.range U.ι.base) (Set.range i.base) := by
  let I := Scheme.IdealSheafData.vanishingIdeal U.compl
  let : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ X ↘ Spec (.of k)⟩
  refine ⟨I.subscheme, inferInstance, inferInstance,
    inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ X ↘ Spec (.of k))),
    inferInstanceAs (QuasiCompact (I.subschemeι ≫ X ↘ Spec (.of k))),
    inferInstanceAs (IsSeparated (I.subschemeι ≫ X ↘ Spec (.of k))), I.subschemeι,
    inferInstance, ⟨rfl⟩, ?_⟩
  rw [U.range_ι, I.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact isCompl_compl

open TopologicalSpace in
set_option maxHeartbeats 1600000 in
lemma mixed_tensor_pure (hp : F.IsPunctuallyPureOfWeight ι v) (hK : K.IsMixedOfWeightsAtMost ι w) :
    (weilTensor (WeilSheaf.toComplex.obj F) K).IsMixedOfWeightsAtMost ι (w + v) := by
  have := isNoetherian_of_locallyOfFiniteType (X ↘ Spec (.of k))
  have aux : ∀ (C : Closeds X) (T : Scheme.{u}) [T.Over (Spec (.of k))]
      [AlgebraicGeometry.IsReduced T] [LocallyOfFiniteType (T ↘ Spec (.of k))]
      [QuasiCompact (T ↘ Spec (.of k))] [IsSeparated (T ↘ Spec (.of k))]
      (g : T ⟶ X) [IsClosedImmersion g], Set.range g ⊆ C →
      ∀ (G : WeilSheaf k ℓ T) (L : WeilComplex k ℓ T),
        G.IsPunctuallyPureOfWeight ι v → L.IsMixedOfWeightsAtMost ι w →
        (weilTensor (WeilSheaf.toComplex.obj G) L).IsMixedOfWeightsAtMost ι (w + v) := by
    intro C
    induction C using WellFoundedLT.induction with
    | ind C ih =>
    intro T _ _ _ _ _ g _ hg G L hG hL
    cases isEmpty_or_nonempty T
    · exact fun _ ↦ WeilSheaf.isMixedOfWeightsAtMost_of_isEmpty _ _
    have := isNoetherian_of_locallyOfFiniteType (T ↘ Spec (.of k))
    obtain ⟨U, hd, hl⟩ := WeilSheaf.exists_dense_isLisse_upperStar G
    obtain ⟨t, ht⟩ := hd.nonempty
    obtain ⟨Z, _, _, _, _, _, i, _, _, hc⟩ := exists_complement_over (k := k) U
    let B : Closeds X := ⟨Set.range (i ≫ g), (i ≫ g).isClosedEmbedding.isClosed_range⟩
    have hlt : B < C := by
      refine lt_of_le_not_ge (fun _ ⟨z, hz⟩ ↦ hg ⟨i z, hz⟩) fun h ↦ ?_
      obtain ⟨z, hz⟩ := h (hg ⟨t, rfl⟩)
      have hei : i z = t := g.isClosedEmbedding.injective hz
      exact Set.disjoint_left.1 hc.disjoint ⟨⟨t, ht⟩, rfl⟩ ⟨z, hei⟩
    have : NoetherianSpace U.toScheme := inferInstanceAs (NoetherianSpace (U : Set T))
    have : IsSeparated (U.toScheme ↘ Spec (.of k)) := by rw [← comp_over U.ι]; infer_instance
    have : QuasiCompact (U.toScheme ↘ Spec (.of k)) := by rw [← comp_over U.ι]; infer_instance
    exact mixed_tensor_glue U.ι i hc (mixed_tensor_lisse hl (hG.upperStar U.ι) (hL.upperStar U.ι))
      (ih B hlt _ (i ≫ g) subset_rfl _ _ (hG.upperStar i) (hL.upperStar i))
  let U : X.Opens := ⊥
  have : IsEmpty U.toScheme := ⟨fun x ↦ x.2⟩
  have : IsSeparated (U.toScheme ↘ Spec (.of k)) := by rw [← comp_over U.ι]; infer_instance
  have : QuasiCompact (U.toScheme ↘ Spec (.of k)) := by rw [← comp_over U.ι]; infer_instance
  obtain ⟨Z, _, _, _, _, _, i, _, _, hc⟩ := exists_complement_over (k := k) U
  exact mixed_tensor_glue U.ι i hc (fun _ ↦ WeilSheaf.isMixedOfWeightsAtMost_of_isEmpty _ _)
    (aux ⊤ Z i (Set.subset_univ _) _ _ (hp.upperStar i) (hK.upperStar i))

lemma mixed_tensor (hK : K.IsMixedOfWeightsAtMost ι v) (hM : M.IsMixedOfWeightsAtMost ι w) :
    (weilTensor K M).IsMixedOfWeightsAtMost ι (v + w) := by
  obtain ⟨Φ, _, _, e⟩ := weilTensor_exact M
  refine (mixed_map_add Φ w ?_ hK).of_iso (e _).some
  intro t G hG
  rw [WeilSheaf.isMixedOfWeightsAtMost_iff_filtrationClosure] at hG
  induction hG with
  | of_isZero hz =>
    exact isMixedOfWeightsAtMost_of_isZero (Φ.map_isZero (WeilSheaf.toComplex.map_isZero hz)) _
  | @of_mono A B i _ _ hQ ih =>
    have hs : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
      .mk' (ShortComplex.cokernelSequence_exact i) inferInstance inferInstance
    refine IsMixedOfWeightsAtMost.of_distTriang _
      (Φ.map_distinguished _ (WeilSheaf.singleTriangle_distinguished hs)) ih ?_
    obtain ⟨u, hu, hp⟩ := hQ
    refine ((mixed_tensor_pure hp hM).of_iso (e _).some.symm).mono_weight ?_
    linarith

open Opposite ProEtaleWeilSheaf in
lemma weilHom_target_iso (K : WeilComplex k ℓ X) {A B : WeilComplex k ℓ X} (e : A ≅ B) :
    Nonempty (weilHom K A ≅ weilHom K B) := by
  let C := (nativeDerivedClosedComparison k ℓ X).homModels
  let E := (WeilComplex.objectProperty k ℓ X).ι.mapIso e
  exact ⟨ObjectProperty.isoMk _ ((C.nativeModel A.obj).symm.app (op K.obj) ≪≫
    (Prod.sectR (op K.obj) _ ⋙ C.weilHom).mapIso E ≪≫ (C.nativeModel B.obj).app (op K.obj))⟩

lemma mixed_weilHom (hK : K.IsMixedOfWeightsAtMost ι v) (hM : WeilWeightGE ι w M) :
    WeilWeightGE ι (w - v) (weilHom K M) := by
  have := isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (X ↘ Spec (.of k))
  obtain ⟨b⟩ := nonempty_iso_verdierDual_rightOp_comp_verdierDual k ℓ X
  let D := WeilComplex.verdierDual k ℓ X
  let e : M ≅ weilDual (weilDual M) := b.app M
  let r := (weilHom_target_iso K e).some ≪≫ (weilTensor_dual K (weilDual M)).some.symm
  unfold WeilWeightGE at *
  rw [show -(w - v) = v + -w by ring]
  exact (mixed_tensor hK hM).of_iso (b.app _ ≪≫ D.mapIso r.op)

theorem tensorWeights : TensorWeightsStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ _ ι v w K M hK
  refine ⟨mixed_tensor hK, fun hM ↦ ⟨mixed_weilHom hK hM, fun i ↦ ?_⟩⟩
  have h := ((cohomologyWeights k ℓ X (weilHom K M) i).2 ι (w - v)).2.1
    (mixed_weilHom hK hM)
  exact ⟨h.1, fun hlt ↦ h.2.1 (by linarith)⟩

end Langlands.Geometry.Perverse
