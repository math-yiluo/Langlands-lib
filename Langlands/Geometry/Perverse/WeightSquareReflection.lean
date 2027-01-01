import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.FlatSingle.TopHomology
import WeilConjectures.WeilSheaf.LisseFiltration
import Langlands.Geometry.Perverse.TensorWeightsProof
import Langlands.Geometry.Perverse.WeilMixedProof
import WeilConjectures.WeilSheaf.Native.NativePullTensor
import WeilConjectures.WeilSheaf.HomotopyInvariance.Basic
import WeilConjectures.WeilSheaf.StalkTensor
import WeilConjectures.DeligneLaumon.Reduction.MixedStalk

/-! # Detecting upper weights of mixed complexes by their tensor squares -/

noncomputable section
universe u
open CategoryTheory Limits Pretriangulated AlgebraicGeometry AlgebraicGeometry.WeilComplex
open scoped CategoryTheory.Obj
namespace Langlands.Geometry.Perverse.WeightAmplification

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  {ι : PadicAlgCl ℓ →+* ℂ} {v w : ℝ} {K M : WeilComplex k ℓ X} {F : WeilSheaf k ℓ X}

local instance (priority := 20000) squareHasDerived : HasDerivedCategory.{u + 1} (ProEtaleWeilSheaf k ℓ X) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

open _root_.DerivedCategory

private def LisseCoh (L : WeilComplex k ℓ X) : Prop :=
  ∀ i, ((homologySheaf i).obj L).IsLisse

set_option maxHeartbeats 1000000 in
private lemma lisseInduction (P : ℤ → WeilComplex k ℓ X → Prop)
    (base : ∀ d L, IsZero L → P d L)
    (step : ∀ d (T : Triangle (WeilComplex k ℓ X)), T ∈ distTriang _ →
      T.obj₁.obj.IsLE (d - 1) → T.obj₂.obj.IsLE d → LisseCoh T.obj₁ → LisseCoh T.obj₂ →
      ∀ G : WeilSheaf k ℓ X, G.IsLisse → (T.obj₃ ≅ singleComplex d G) →
      P (d - 1) T.obj₁ → P d T.obj₂)
    (d : ℤ) (hd : K.obj.IsLE d) (hl : LisseCoh K) : P d K := by
  let J := (WeilComplex.objectProperty k ℓ X).ι
  obtain ⟨a, ha⟩ := K.property.1.1
  suffices aux : ∀ (n : ℕ) (b : ℤ) (L : WeilComplex k ℓ X), b < a + n → L.obj.IsGE a →
      L.obj.IsLE b → LisseCoh L → P b L from aux (d - a + 1).toNat d K (by lia) ha hd hl
  intro n
  induction n with
  | zero =>
    intro b L hb _ _ _
    exact base _ _ (IsZero.of_full_of_faithful_of_isZero J _ (TStructure.t.isZero L.obj b a (by lia)))
  | succ n ih =>
    intro b L hb h₁ h₂ hl
    obtain ⟨A, Z, f, g, h, ht, hA, hZ, ha', hz'⟩ := exists_distTriang_truncLT L b
    let T := Triangle.mk f g h
    have := hz' b h₂
    obtain ⟨G, ⟨e⟩, ⟨eg⟩⟩ := exists_iso_singleComplex Z b
    have : IsIso ((homologyFunctor _ b).map g.hom) :=
      @isIso_homologyFunctor_map_mor₂_of_isLE_of_isGE _ _ _ _
        (J.mapTriangle.obj T) ht b b le_rfl hA hZ
    let eg' := asIso ((homologyFunctor _ b).map g.hom)
    have hG : G.IsLisse := (hl b).of_iso (ObjectProperty.isoMk _ (eg' ≪≫ eg))
    have hAl : LisseCoh A := by
      intro i
      by_cases hi : i < b
      · have : IsIso ((homologyFunctor _ i).map f.hom) :=
          @isIso_homologyFunctor_map_mor₁_of_isLE_of_isGE _ _ _ _
            (J.mapTriangle.obj T) ht b i hi hA hZ
        exact (hl i).of_iso (ObjectProperty.isoMk _ (asIso ((homologyFunctor _ i).map f.hom)).symm)
      · exact WeilSheaf.isLisse_of_isZero
          ((isZero_homologySheaf_obj_iff i A).2 (isZero_of_isLE A.obj (b - 1) i (by lia)))
    exact step b T ht hA h₂ hAl hl G hG e (ih _ _ (by lia) (ha' a h₁) hA hAl)

omit [LocallyOfFiniteType (X ↘ Spec (.of k))] in
private lemma transferLE (e : K ≅ M) {d : ℤ} (h : K.obj.IsLE d) : M.obj.IsLE d :=
  TStructure.t.isLE_of_iso (X := K.obj) ((WeilComplex.objectProperty k ℓ X).ι.mapIso e) d

set_option maxHeartbeats 800000 in
private lemma mapLE (Φ : WeilComplex k ℓ X ⥤ WeilComplex k ℓ X)
    [Φ.CommShift ℤ] [Φ.IsTriangulated] (c : ℤ)
    (hΦ : ∀ G : WeilSheaf k ℓ X, G.IsLisse → (Φ.obj (WeilSheaf.toComplex.obj G)).obj.IsLE c)
    (d : ℤ) (hd : K.obj.IsLE d) (hl : LisseCoh K) : (Φ.obj K).obj.IsLE (d + c) := by
  let J := (WeilComplex.objectProperty k ℓ X).ι
  refine lisseInduction (fun b L ↦ (Φ.obj L).obj.IsLE (b + c)) ?_ ?_ d hd hl
  · intro b L hz
    exact TStructure.t.isLE_of_isZero (J.map_isZero (Φ.map_isZero hz)) _
  · intro b T ht _ _ _ _ G hG e ih
    refine TStructure.t.isLE₂ (J.mapTriangle.obj (Φ.mapTriangle.obj T))
      (Φ.map_distinguished T ht) _ (TStructure.t.isLE_of_le (Φ.obj T.obj₁).obj (b - 1 + c) (b + c) (by lia)) ?_
    let E := Φ.mapIso (e ≪≫ singleComplexIsoShift b G) ≪≫
      (Φ.commShiftIso (-b)).app (WeilSheaf.toComplex.obj G)
    have := hΦ G hG
    have : (Φ.obj (WeilSheaf.toComplex.obj G)).obj⟦-b⟧.IsLE (b + c) :=
      TStructure.t.isLE_shift _ c (-b) (b + c) (by lia)
    let E' := J.mapIso E ≪≫ (J.commShiftIso (-b)).app (Φ.obj (WeilSheaf.toComplex.obj G))
    exact TStructure.t.isLE_of_iso (X := (Φ.obj (WeilSheaf.toComplex.obj G)).obj⟦-b⟧) E'.symm _

variable [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]

private lemma sheafSquare (hl : F.IsLisse) (hm : F.IsMixedOfWeightsAtMost ι w)
    (hs : (F.tensorObj F hl).IsMixedOfWeightsAtMost ι (2 * v)) :
    F.IsMixedOfWeightsAtMost ι v := by
  apply hm.of_hasWeightsAtMost
  intro x α hα
  have h := hs.hasWeightsAtMost x (α * α) (WeilSheaf.hasEigenvalue_stalk_tensorObj hl hα hα)
  have hq : (0 : ℝ) < (X ↘ Spec (.of k)).residueCard x.1 := by
    exact_mod_cast WeilSheaf.residueCard_pos (k₀ := k) x
  rw [map_mul, norm_mul, show 2 * v / 2 = v / 2 + v / 2 by ring, Real.rpow_add hq] at h
  exact le_of_sq_le_sq (by simpa only [sq] using h) (by positivity)

lemma pullWeilTensor {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
    [IsSeparated (Y ↘ Spec (.of k))] (f : Y ⟶ X) [f.IsOver (Spec (.of k))]
    (K M : WeilComplex k ℓ X) :
    Nonempty ((upperStar f).obj (weilTensor K M) ≅
      weilTensor ((upperStar f).obj K) ((upperStar f).obj M)) :=
  ⟨ObjectProperty.isoMk _ ((ProEtaleWeilSheaf.nativePullTensor k ℓ f).app (K.obj, M.obj))⟩

private lemma tensorLE (d c : ℤ) (hd : K.obj.IsLE d) (hc : M.obj.IsLE c)
    (hl : LisseCoh K) (hm : LisseCoh M) : (weilTensor K M).obj.IsLE (d + c) := by
  obtain ⟨Φ, _, _, e⟩ := weilTensor_exact M
  suffices (Φ.obj K).obj.IsLE (d + c) from transferLE (e K).some this
  refine mapLE Φ c ?_ d hd hl
  intro G hG
  let A := WeilSheaf.toComplex.obj G
  obtain ⟨Ψ, _, _, u⟩ := weilTensor_exact A
  let E := (u M).some ≪≫ (weilTensor_symmetry M A).some ≪≫ (e A).some.symm
  suffices (Ψ.obj M).obj.IsLE (c + 0) by
    rw [add_zero] at this
    exact transferLE E this
  refine mapLE Ψ 0 ?_ c hc hm
  intro H _
  let B := WeilSheaf.toComplex.obj H
  let D := (u B).some ≪≫ (weilTensor_symmetry B A).some ≪≫ (weilTensor_sheaves G H hG).some
  have : (WeilSheaf.toComplex.obj (G.tensorObj H hG)).obj.IsLE 0 :=
    inferInstanceAs (IsLE ((singleFunctor _ 0).obj (G.tensorObj H hG).obj) 0)
  exact transferLE D.symm this

omit [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))] in
private lemma topIso (T : Triangle (WeilComplex k ℓ X)) (ht : T ∈ distTriang _)
    (q : ℤ) (ha : T.obj₁.obj.IsLE (q - 1)) :
    Nonempty ((homologySheaf q).obj T.obj₂ ≅ (homologySheaf q).obj T.obj₃) := by
  let J := (WeilComplex.objectProperty k ℓ X).ι
  have : IsIso ((homologyFunctor _ q).map T.mor₂.hom) :=
    @isIso_homologyFunctor_map_mor₂_of_isLE _ _ _ _ (J.mapTriangle.obj T) ht q ha
  let a := asIso ((homologyFunctor _ q).map T.mor₂.hom)
  exact ⟨ObjectProperty.isoMk _ a⟩

private lemma topTensorIso (T : Triangle (WeilComplex k ℓ X)) (ht : T ∈ distTriang _)
    (q : ℤ) (ha : (weilTensor T.obj₁ K).obj.IsLE (q - 1)) :
    Nonempty ((homologySheaf q).obj (weilTensor T.obj₂ K) ≅
      (homologySheaf q).obj (weilTensor T.obj₃ K)) := by
  obtain ⟨Φ, _, _, e⟩ := weilTensor_exact K
  obtain ⟨a⟩ := topIso (Φ.mapTriangle.obj T) (Φ.map_distinguished T ht) q
    (transferLE (e _).some.symm ha)
  exact ⟨(homologySheaf q).mapIso (e _).some.symm ≪≫ a ≪≫ (homologySheaf q).mapIso (e _).some⟩

private lemma tensorSingle (d : ℤ) (e : K ≅ singleComplex d F) (M : WeilComplex k ℓ X) :
    Nonempty (weilTensor K M ≅ (weilTensor (WeilSheaf.toComplex.obj F) M)⟦-d⟧) := by
  obtain ⟨Φ, _, _, u⟩ := weilTensor_exact M
  exact ⟨(u K).some.symm ≪≫ Φ.mapIso (e ≪≫ singleComplexIsoShift d F) ≪≫
    (Φ.commShiftIso (-d)).app _ ≪≫ (shiftFunctor _ (-d)).mapIso (u _).some⟩

private lemma squareSingle (d : ℤ) (e : K ≅ singleComplex d F) (hl : F.IsLisse) :
    Nonempty (weilTensor K K ≅ singleComplex (d+d) (F.tensorObj F hl)) := by
  let G := WeilSheaf.toComplex.obj F
  let H := WeilSheaf.toComplex.obj (F.tensorObj F hl)
  let S := shiftFunctor (WeilComplex k ℓ X) (-d)
  exact ⟨(tensorSingle d e K).some ≪≫ S.mapIso ((weilTensor_symmetry G K).some ≪≫
    (tensorSingle d e G).some ≪≫ S.mapIso (weilTensor_sheaves F F hl).some) ≪≫
    (shiftFunctorAdd' _ (-d) (-d) (-(d+d)) (by lia)).symm.app H ≪≫
    (singleComplexIsoShift (d+d) _).symm⟩

private lemma topSquare (T : Triangle (WeilComplex k ℓ X)) (ht : T ∈ distTriang _)
    (d : ℤ) (ha : T.obj₁.obj.IsLE (d-1)) (hb : T.obj₂.obj.IsLE d)
    (hla : LisseCoh T.obj₁) (hlb : LisseCoh T.obj₂) (hl : F.IsLisse)
    (e : T.obj₃ ≅ singleComplex d F) :
    Nonempty ((homologySheaf (d+d)).obj (weilTensor T.obj₂ T.obj₂) ≅ F.tensorObj F hl) := by
  have hz : T.obj₃.obj.IsLE d := transferLE e.symm
    (inferInstanceAs (IsLE ((singleFunctor _ d).obj F.obj) d))
  have hlz : LisseCoh T.obj₃ := by
    intro i
    by_cases hi : i = d
    · subst i
      exact hl.of_iso ((homologySheaf d).mapIso e ≪≫ homologySheafSingleComplexIso d F).symm
    · exact WeilSheaf.isLisse_of_isZero ((isZero_homologySheaf_singleComplex hi F).of_iso
        ((homologySheaf i).mapIso e))
  have h₁ := tensorLE _ _ ha hb hla hlb
  have h₂ := tensorLE _ _ ha hz hla hlz
  rw [show d - 1 + d = d + d - 1 by lia] at h₁ h₂
  exact ⟨(topTensorIso T ht (d+d) h₁).some ≪≫
    (homologySheaf _).mapIso (weilTensor_symmetry _ _).some ≪≫ (topTensorIso T ht (d+d) h₂).some ≪≫
    (homologySheaf _).mapIso (squareSingle d e hl).some ≪≫ homologySheafSingleComplexIso _ _⟩

private lemma topWeight (T : Triangle (WeilComplex k ℓ X)) (ht : T ∈ distTriang _)
    (d : ℤ) (ha : T.obj₁.obj.IsLE (d-1)) (hb : T.obj₂.obj.IsLE d)
    (hla : LisseCoh T.obj₁) (hlb : LisseCoh T.obj₂) (hl : F.IsLisse)
    (e : T.obj₃ ≅ singleComplex d F) (hm : T.obj₂.IsMixedOfWeightsAtMost ι w)
    (hs : (weilTensor T.obj₂ T.obj₂).IsMixedOfWeightsAtMost ι (2 * v)) :
    T.obj₃.IsMixedOfWeightsAtMost ι v := by
  have hF := (hm d).of_iso ((topIso T ht d ha).some ≪≫
    (homologySheaf d).mapIso e ≪≫ homologySheafSingleComplexIso d F)
  have hFF := (hs (d+d)).of_iso (topSquare T ht d ha hb hla hlb hl e).some
  have h := sheafSquare (v := v + d) hl hF (hFF.mono_weight (by push_cast; linarith))
  have h' := ((isMixedOfWeightsAtMost_toComplex_iff F).2 h).shift (-d)
  exact (h'.of_iso (e ≪≫ singleComplexIsoShift d F).symm).mono_weight (by push_cast; linarith)

omit [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))] in
private lemma firstWeight (T : Triangle (WeilComplex k ℓ X)) (ht : T ∈ distTriang _)
    (hb : T.obj₂.IsMixedOfWeightsAtMost ι w) (hz : T.obj₃.IsMixedOfWeightsAtMost ι (w+1)) :
    T.obj₁.IsMixedOfWeightsAtMost ι w := by
  exact IsMixedOfWeightsAtMost.of_distTriang _ (inv_rot_of_distTriang T ht)
    ((hz.shift (-1)).mono_weight (by push_cast; linarith)) hb

private lemma tensorFirstWeight (T : Triangle (WeilComplex k ℓ X)) (ht : T ∈ distTriang _)
    (hb : (weilTensor T.obj₂ K).IsMixedOfWeightsAtMost ι w)
    (hz : (weilTensor T.obj₃ K).IsMixedOfWeightsAtMost ι (w+1)) :
    (weilTensor T.obj₁ K).IsMixedOfWeightsAtMost ι w := by
  obtain ⟨Φ, _, _, e⟩ := weilTensor_exact K
  exact (firstWeight (Φ.mapTriangle.obj T) (Φ.map_distinguished T ht)
    (hb.of_iso (e _).some.symm) (hz.of_iso (e _).some.symm)).of_iso (e _).some

private lemma improveWeight (T : Triangle (WeilComplex k ℓ X)) (ht : T ∈ distTriang _)
    (hz : T.obj₃.IsMixedOfWeightsAtMost ι v)
    (hs : (weilTensor T.obj₂ T.obj₂).IsMixedOfWeightsAtMost ι (2 * v))
    (ih : ∀ a b : ℝ, T.obj₁.IsMixedOfWeightsAtMost ι b →
      (weilTensor T.obj₁ T.obj₁).IsMixedOfWeightsAtMost ι (2 * a) →
      T.obj₁.IsMixedOfWeightsAtMost ι a)
    (hw : v ≤ w) (hb : T.obj₂.IsMixedOfWeightsAtMost ι (w+1)) :
    T.obj₂.IsMixedOfWeightsAtMost ι w := by
  have ha := firstWeight T ht hb (hz.mono_weight (by linarith))
  have hab := tensorFirstWeight T ht (hs.mono_weight (show 2 * v ≤ 2 * w by linarith))
    ((mixed_tensor hz hb).mono_weight (by linarith))
  have haa := tensorFirstWeight T ht (hab.of_iso (weilTensor_symmetry _ _).some)
    ((mixed_tensor hz ha).mono_weight (by linarith))
  exact .of_distTriang T ht (ih w _ ha haa) (hz.mono_weight hw)

private lemma lisseSquare (hl : LisseCoh K) (hm : K.IsMixedOfWeightsAtMost ι w)
    (hs : (weilTensor K K).IsMixedOfWeightsAtMost ι (2 * v)) :
    K.IsMixedOfWeightsAtMost ι v := by
  obtain ⟨d, hd⟩ := K.property.1.2
  refine lisseInduction (fun _ L ↦ ∀ a b : ℝ, L.IsMixedOfWeightsAtMost ι b →
    (weilTensor L L).IsMixedOfWeightsAtMost ι (2 * a) → L.IsMixedOfWeightsAtMost ι a)
    ?_ ?_ d hd hl v w hm hs
  · intro _ L hz _ _ _ _
    exact isMixedOfWeightsAtMost_of_isZero hz _
  · intro b T ht ha hb hla hlb F hF e ih v' w' hL hLL
    have hz := topWeight T ht b ha hb hla hlb hF e hL hLL
    obtain ⟨n, hn⟩ := exists_nat_gt (w' - v')
    suffices ∀ m : ℕ, T.obj₂.IsMixedOfWeightsAtMost ι (v' + m) →
        T.obj₂.IsMixedOfWeightsAtMost ι v' from this n (hL.mono_weight (by linarith))
    intro m
    induction m with
    | zero => simpa only [Nat.cast_zero, add_zero] using (id :
        T.obj₂.IsMixedOfWeightsAtMost ι v' → T.obj₂.IsMixedOfWeightsAtMost ι v')
    | succ m hm =>
      intro h
      rw [Nat.cast_succ, ← add_assoc] at h
      exact hm (improveWeight T ht hz hLL ih (by simp) h)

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
lemma reflectSquare (hm : K.IsMixedOfWeightsAtMost ι w)
    (hs : (weilTensor K K).IsMixedOfWeightsAtMost ι (2 * v)) :
    K.IsMixedOfWeightsAtMost ι v := by
  have := isNoetherian_of_locallyOfFiniteType (X ↘ Spec (.of k))
  have aux : ∀ (C : Closeds X) (T : Scheme.{u}) [T.Over (Spec (.of k))]
      [AlgebraicGeometry.IsReduced T] [LocallyOfFiniteType (T ↘ Spec (.of k))]
      [QuasiCompact (T ↘ Spec (.of k))] [IsSeparated (T ↘ Spec (.of k))]
      (g : T ⟶ X) [IsClosedImmersion g], Set.range g ⊆ C →
      ∀ L : WeilComplex k ℓ T, L.IsMixedOfWeightsAtMost ι w →
        (weilTensor L L).IsMixedOfWeightsAtMost ι (2 * v) → L.IsMixedOfWeightsAtMost ι v := by
    intro C
    induction C using WellFoundedLT.induction with
    | ind C ih =>
    intro T _ _ _ _ _ g _ hg L hL hLL
    cases isEmpty_or_nonempty T
    · exact fun _ ↦ WeilSheaf.isMixedOfWeightsAtMost_of_isEmpty _ _
    have := isNoetherian_of_locallyOfFiniteType (T ↘ Spec (.of k))
    obtain ⟨U, hd, hl⟩ := WeilComplex.exists_dense_isLisse_homologySheaf_upperStar L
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
    have hu := lisseSquare hl (hL.upperStar U.ι)
      ((hLL.upperStar U.ι).of_iso (pullWeilTensor U.ι L L).some)
    have hz := ih B hlt _ (i ≫ g) subset_rfl _ (hL.upperStar i)
      ((hLL.upperStar i).of_iso (pullWeilTensor i L L).some)
    exact .of_openClosed hc (.derivedLowerShriek_of_isOpenImmersion U.ι hu)
      (.derivedLowerStar_of_isClosedImmersion i hz)
  let U : X.Opens := ⊥
  have : IsEmpty U.toScheme := ⟨fun x ↦ x.2⟩
  have : IsSeparated (U.toScheme ↘ Spec (.of k)) := by rw [← comp_over U.ι]; infer_instance
  have : QuasiCompact (U.toScheme ↘ Spec (.of k)) := by rw [← comp_over U.ι]; infer_instance
  obtain ⟨Z, _, _, _, _, _, i, _, _, hc⟩ := exists_complement_over (k := k) U
  have hz := aux ⊤ Z i (Set.subset_univ _) _ (hm.upperStar i)
    ((hs.upperStar i).of_iso (pullWeilTensor i K K).some)
  exact .of_openClosed hc (.derivedLowerShriek_of_isOpenImmersion U.ι
    (fun _ ↦ WeilSheaf.isMixedOfWeightsAtMost_of_isEmpty _ _))
    (.derivedLowerStar_of_isClosedImmersion i hz)

end Langlands.Geometry.Perverse.WeightAmplification
