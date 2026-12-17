import Langlands.Ngo.Counting.ConnectedFamily
import Langlands.Ngo.Counting.GeometricCompactProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleAdditive
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleShift
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarUnitCoherence
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PadicAlgClSections
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CompactlySupported
import WeilConjectures.TraceFormula.BaseChangeCoherence

/-! # Constancy of compact pullbacks in a connected family -/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Scheme
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Ngo.Counting

universe u

namespace ConnectedFamily

section Evaluation

variable {C D : Type*} [Category C] [Category D]

/-- Restrict along a section of the base map, identifying the pullback of a constant
complex with its value. -/
private def evaluate {F : C ⥤ D} {G : D ⥤ C} (s : 𝟭 C ≅ F ⋙ G) {X Y : C}
    (a : F.obj X ⟶ F.obj Y) : X ⟶ Y :=
  s.hom.app X ≫ G.map a ≫ s.inv.app Y

private lemma evaluate_map {F : C ⥤ D} {G : D ⥤ C} (s : 𝟭 C ≅ F ⋙ G) {X Y : C}
    (a : X ⟶ Y) : evaluate s (F.map a) = a := by
  have h := s.hom.naturality a
  simp only [Functor.id_map, Functor.comp_map] at h
  rw [evaluate, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

private lemma evaluate_entry {F : C ⥤ D} {G : D ⥤ C} (s : 𝟭 C ≅ F ⋙ G) {X Y P : C}
    (a : F.obj P ⟶ F.obj P) (i : X ⟶ P) (p : P ⟶ Y) :
    i ≫ evaluate s a ≫ p = evaluate s (F.map i ≫ a ≫ F.map p) := by
  have hi := s.hom.naturality i
  have hp := s.inv.naturality p
  simp only [Functor.id_map, Functor.comp_map] at hi hp
  simp only [evaluate, Functor.map_comp, Category.assoc, reassoc_of% hi, hp]

variable [Preadditive C] [Preadditive D]

/-- Subtract the constant lift of the first evaluation. Its difference from `a`
evaluates to zero, which rules out the invertible case on a nonzero object. -/
private lemma evaluate_eq_of_simple {F : C ⥤ D} {G H : D ⥤ C} [G.Additive]
    (s : 𝟭 C ≅ F ⋙ G) (t : 𝟭 C ≅ F ⋙ H) {X : C}
    (hs : ∀ f : F.obj X ⟶ F.obj X, f = 0 ∨ IsIso f)
    (a : F.obj X ⟶ F.obj X) : evaluate s a = evaluate t a := by
  by_cases hx : 𝟙 X = 0
  · exact ((IsZero.iff_id_eq_zero _).mpr hx).eq_of_src _ _
  rcases hs (a - F.map (evaluate s a)) with h | h
  · exact (evaluate_map t (evaluate s a)).symm.trans (congrArg (evaluate t) (sub_eq_zero.mp h).symm)
  · have h0 : evaluate s (a - F.map (evaluate s a)) = 0 := by
      rw [show evaluate s (a - F.map (evaluate s a)) =
          evaluate s a - evaluate s (F.map (evaluate s a)) by
        simp only [evaluate, Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub],
        evaluate_map, sub_self]
    have he : IsIso (evaluate s (a - F.map (evaluate s a))) := by
      change IsIso (s.hom.app X ≫ G.map (a - F.map (evaluate s a)) ≫ s.inv.app X)
      infer_instance
    exact (hx (by rw [← cancel_mono (evaluate s (a - F.map (evaluate s a))), Category.id_comp,
      zero_comp, h0])).elim

variable [HasShift C ℤ]
  [HasShift D ℤ]

omit [Preadditive C] in
private lemma simple_shift (F : C ⥤ D) [F.CommShift ℤ] (E : C)
    (hs : ∀ f : F.obj E ⟶ F.obj E, f = 0 ∨ IsIso f) (n : ℤ)
    (f : F.obj (E⟦n⟧) ⟶ F.obj (E⟦n⟧)) : f = 0 ∨ IsIso f := by
  let e := (F.commShiftIso n).app E
  let S := shiftFunctor D n
  have := Functor.preservesZeroMorphisms_of_isLeftAdjoint S
  obtain ⟨a, ha⟩ := S.map_surjective (e.inv ≫ f ≫ e.hom)
  have h : f = e.hom ≫ S.map a ≫ e.inv := by rw [ha]; simp
  rw [h]
  rcases hs a with h | h
  · left
    rw [h, Functor.map_zero, zero_comp, comp_zero]
  · right
    infer_instance

/-- Compare the two evaluations on each entry of a decomposition into shifts. -/
private lemma evaluate_eq [∀ n : ℤ, (shiftFunctor C n).Additive]
    {F : C ⥤ D} [F.CommShift ℤ] {G H : D ⥤ C} [G.Additive]
    (s : 𝟭 C ≅ F ⋙ G) (t : 𝟭 C ≅ F ⋙ H) {E P : C}
    (d : ShiftDecomposition E P)
    (hd : ∀ m n : ℤ, m ≠ n → Subsingleton (E⟦m⟧ ⟶ E⟦n⟧))
    (hs : ∀ f : F.obj E ⟶ F.obj E, f = 0 ∨ IsIso f)
    (a : F.obj P ⟶ F.obj P) : evaluate s a = evaluate t a := by
  have he (m n : ℤ) (b : F.obj (E⟦m⟧) ⟶ F.obj (E⟦n⟧)) : evaluate s b = evaluate t b := by
    by_cases h : m = n
    · subst n
      exact evaluate_eq_of_simple s t (simple_shift F E hs m) b
    · exact (hd m n h).elim _ _
  apply d.isBilimitBicone.isColimit.hom_ext
  intro j
  apply d.isBilimitBicone.isLimit.hom_ext
  intro k
  change (d.incl j.as ≫ evaluate s a) ≫ d.proj k.as = (d.incl j.as ≫ evaluate t a) ≫ d.proj k.as
  rw [Category.assoc, Category.assoc, evaluate_entry, evaluate_entry]
  exact he _ _ _

end Evaluation

attribute [local instance 20000] AlgebraicGeometry.ProEtale.sheafBraidedCategory
attribute [local instance] boundedConstructibleBraiding

section Connected

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- On a connected scheme a continuous coefficient function is constant. -/
private lemma scalar_dichotomy (U : Type u) [TopologicalSpace U] [ConnectedSpace U]
    (f : PadicAlgCl.finiteIntermediateFieldValued ℓ U) : f = 0 ∨ IsUnit f := by
  let x : U := Classical.arbitrary U
  have h (y : U) : f.1 y = f.1 x :=
    (isPreconnected_range f.1.continuous).subsingleton (Set.mem_range_self y) (Set.mem_range_self x)
  by_cases hz : f.1 x = 0
  · exact .inl (Subtype.ext (ContinuousMap.ext fun y ↦ (h y).trans hz))
  obtain ⟨E, hE, hmem⟩ := f.2
  let g : PadicAlgCl.finiteIntermediateFieldValued ℓ U :=
    ⟨ContinuousMap.const U (f.1 x)⁻¹, E, hE, fun _ ↦ inv_mem (hmem x)⟩
  refine .inr (isUnit_iff_exists_inv.mpr ⟨g, Subtype.ext (ContinuousMap.ext fun y ↦ ?_)⟩)
  change f.1 y * (f.1 x)⁻¹ = 1
  rw [h y, mul_inv_cancel₀ hz]

private lemma simple_image {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] (F : C ⥤ D) [F.Full] [F.Additive] {X : C} {Y : D} (e : F.obj X ≅ Y)
    (hs : ∀ f : X ⟶ X, f = 0 ∨ IsIso f) (a : Y ⟶ Y) : a = 0 ∨ IsIso a := by
  obtain ⟨f, hf⟩ := F.map_surjective (e.hom ≫ a ≫ e.inv)
  have h : a = e.inv ≫ F.map f ≫ e.hom := by rw [hf]; simp
  rw [h]
  rcases hs f with h | h
  · left
    rw [h, Functor.map_zero, zero_comp, comp_zero]
  · right
    infer_instance

variable {K : Type u} [Field K] [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (T : Over (Spec (.of K))) [LocallyOfFiniteType T.hom] [QuasiCompact T.hom] [IsSeparated T.hom]

omit [Fact (ringChar K).Prime] in
set_option maxHeartbeats 1000000 in
/-- Every endomorphism of the unit comes from a continuous coefficient function. -/
private lemma unit_dichotomy [ConnectedSpace T.left]
    (a : 𝟙_ (Dᵇc(T.left)⟦Profinite.padicAlgClRingObj ℓ⟧) ⟶ 𝟙_ _) : a = 0 ∨ IsIso a := by
  let A := Mod (Sheaf (Scheme.ProEt.topology T.left) Ab.{u + 1})
    (condensedRingObj (Profinite.padicAlgClRingObj ℓ) T.left)
  let I := (boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) T.left)).ι
  suffices I.map a = 0 ∨ IsIso (I.map a) by
    rcases this with h | h
    · exact Or.inl (I.map_injective (h.trans (I.map_zero _ _).symm))
    · exact Or.inr (isIso_of_reflects_iso a I)
  have : CompactSpace T.left := QuasiCompact.compactSpace_of_compactSpace T.hom
  have : QuasiSeparatedSpace T.left := quasiSeparatedSpace_of_quasiSeparated T.hom
  let : IsGrothendieckAbelian.{u + 1} A := Mod.isGrothendieckAbelian _
  let : HasDerivedCategory.{u + 1} A := HasDerivedCategory.ofIsGrothendieckAbelian A
  have hc : IsCommMonObj (condensedRingObj (Profinite.padicAlgClRingObj ℓ) T.left) :=
    isCommMonObj_condensedRingObj _ _
  let : MonoidalClosed A := @Mod.monoidalClosed _ _ _ _ _ _ _ _ _ hc
  let : SymmetricCategory A := @Mod.symmetricCategory _ _ _ _ _ _ _ _ _ hc
  let : Abelian.HasFunctorialFlatResolution A :=
    @Mod.hasFunctorialFlatResolution _ _ _ _ _ _ _ _ _ hc inferInstance
  refine simple_image (DerivedCategory.singleFunctor A 0) (DerivedCategory.singleFunctorObjUnitIso A)
    ?_ (I.map a)
  intro f
  let φ : PadicAlgCl.finiteIntermediateFieldValued ℓ T.left →+* End (𝟙_ A) :=
    Mod.regularEndRingHom.comp (padicAlgClSectionRingHom ℓ T.left)
  have hφ : Function.Surjective φ :=
    Mod.regularEndRingHom_bijective.2.comp (padicAlgClSectionRingHom_bijective ℓ T.left).2
  obtain ⟨b, hb⟩ := hφ (End.of f)
  rcases scalar_dichotomy ℓ T.left b with h | h
  · rw [h, map_zero] at hb
    exact .inl (congrArg End.asHom hb.symm)
  · exact .inr ((isUnit_iff_isIso (End.of f)).mp (hb ▸ h.map φ))

end Connected

section BaseChange

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] {X T P : Over (Spec (.of K))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType T.hom] [QuasiCompact T.hom] [IsSeparated T.hom]
    [LocallyOfFiniteType P.hom] [QuasiCompact P.hom] [IsSeparated P.hom]

local notation "star" => boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ

/-- The canonical identification used to evaluate a constant complex at a point. -/
private def sectionIso (s : point K ⟶ T) : 𝟭 _ ≅ star (toPoint T) ⋙ star s :=
  (boundedConstructibleUpperStarId _ ℓ (point K)).symm ≪≫
    eqToIso (congrArg (fun r ↦ star r) (toPoint_ext (𝟙 (point K)) (s ≫ toPoint T))) ≪≫
    boundedConstructibleUpperStarComp _ ℓ s (toPoint T)

private lemma constant_eval [IsSepClosed K] [ConnectedSpace T.left] (s t : point K ⟶ T)
    (M : Dᵇc((point K).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (a : (star (toPoint T)).obj M ⟶ (star (toPoint T)).obj M) :
    evaluate (sectionIso ℓ s) a = evaluate (sectionIso ℓ t) a := by
  have : ∀ n : ℤ, (shiftFunctor (Dᵇc((point K).left)⟦Profinite.padicAlgClRingObj ℓ⟧) n).Additive :=
    fun _ ↦ inferInstance
  refine evaluate_eq _ _ (nonempty_shiftDecomposition_point ℓ K M).some
    (subsingleton_hom_shift_unit_point ℓ K) ?_ a
  exact simple_image (𝟭 _) (Functor.Monoidal.εIso (star (toPoint T))) (unit_dichotomy ℓ T)

/-- Base change on the unit with the coefficient identification included. -/
private def exchange {Y : Over (Spec (.of K))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [IsSeparated Y.hom] {f : X ⟶ Y} {p : P ⟶ T} {b : T ⟶ Y} {q : P ⟶ X}
    (sq : IsPullback q p f b) :
    (star b).obj ((boundedConstructibleLowerShriek ℓ f).obj (𝟙_ _)) ≅
      (boundedConstructibleLowerShriek ℓ p).obj (𝟙_ _) :=
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  (asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)).app (𝟙_ _) ≪≫
    (boundedConstructibleLowerShriek ℓ p).mapIso (Functor.Monoidal.εIso (star q)).symm

set_option maxHeartbeats 800000 in
/-- For a square over the identity of the point, the mate description of
base change recovers proper pullback on compact supports. -/
private lemma exchange_point {f : X ⟶ X} [IsProper f.left]
    (sq : IsPullback f (toPoint X) (toPoint X) (𝟙 (point K))) :
    (boundedConstructibleUpperStarId _ ℓ (point K)).inv.app (compactUnit ℓ X) ≫
      (exchange ℓ sq).hom = compactUnitMap ℓ f := by
  have : IsProper (𝟙 (point K) : point K ⟶ point K).left :=
    inferInstanceAs (IsProper (𝟙 (Spec (.of K))))
  let M : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧ := 𝟙_ _
  let N := (star f).obj M
  let R := boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (𝟙 (point K)) ≪≫
    boundedConstructibleLowerStarId ℓ (point K)
  have hβ : (boundedConstructibleLowerShriekSquareIso_padicAlgCl ℓ sq.w).hom.app N ≫
      R.hom.app ((boundedConstructibleLowerShriek ℓ (toPoint X)).obj N) =
      (boundedConstructibleLowerShriekCompToPoint ℓ f).hom.app N := by
    simp only [R, boundedConstructibleLowerShriekSquareIso_padicAlgCl, Iso.trans_hom,
      Iso.symm_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app, Category.assoc]
    rw [boundedConstructibleLowerShriekComp_padicAlgCl_id_right, eqToHom_trans,
      boundedConstructibleLowerShriekCompToPoint_hom_app]
  have hu := unit_mateEquiv_symm
    (boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ f)
    (boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ (𝟙 (point K)))
    (boundedConstructibleLowerShriekSquareIso_padicAlgCl ℓ sq.w).hom M
  rw [← boundedConstructibleLowerShriekBaseChange_padicAlgCl_eq_mateEquiv ℓ sq] at hu
  have hu' := hu =≫ R.hom.app ((boundedConstructibleLowerShriek ℓ (toPoint X)).obj N)
  rw [Category.assoc, hβ, Category.assoc] at hu'
  have hn := R.hom.naturality ((boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq).app M)
  simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, N] at hn hu'
  rw [hn, ← Category.assoc, boundedConstructibleUpperStarLowerShriekAdjunction_id_unit_app] at hu'
  simp only [boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl,
    Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app, Iso.symm_hom,
    Functor.map_comp, Category.assoc] at hu'
  simp only [exchange, Iso.trans_hom, Iso.app_hom, asIso_hom, Functor.mapIso_hom,
    Iso.symm_hom, compactUnitMap, compactUnit, compactPullback_app]
  rw [← Category.assoc, ← hu']

set_option maxHeartbeats 800000 in
private lemma exchange_paste {j : X ⟶ P} {p : P ⟶ T} {q : P ⟶ X} {s : point K ⟶ T}
    (sq₁ : IsPullback j (toPoint X) p s) (sq₂ : IsPullback q p (toPoint X) (toPoint T)) :
    (exchange ℓ (sq₁.paste_horiz sq₂)).hom =
      (boundedConstructibleUpperStarComp _ ℓ s (toPoint T)).hom.app (compactUnit ℓ X) ≫
        (star s).map (exchange ℓ sq₂).hom ≫ (exchange ℓ sq₁).hom := by
  have hn := (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq₁).naturality
    (Functor.Monoidal.εIso (star q)).inv
  simp only [Functor.comp_map, Functor.comp_obj] at hn
  simp only [exchange, Iso.trans_hom, Iso.app_hom, asIso_hom, Functor.mapIso_hom,
    Iso.symm_hom, compactUnit, Functor.map_comp, Category.assoc]
  rw [boundedConstructibleLowerShriekBaseChange_padicAlgCl_paste_horiz ℓ sq₁ sq₂,
    ← boundedConstructibleUpperStarComp_hom_app_unit ℓ j q]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app_assoc]
  rw [Functor.map_comp, ← Category.assoc _ _ ((boundedConstructibleLowerShriek ℓ (toPoint X)).map
    (Functor.Monoidal.εIso (star j)).inv), ← hn, Category.assoc]

private lemma exchange_point_eq {b : point K ⟶ point K} (hb : 𝟙 _ = b)
    {f g : X ⟶ X} [IsProper f.left] (hg : g = f) (sq : IsPullback g (toPoint X) (toPoint X) b) :
    (boundedConstructibleUpperStarId _ ℓ (point K)).inv.app (compactUnit ℓ X) ≫
      (eqToHom (congrArg (fun r ↦ star r) hb)).app (compactUnit ℓ X) ≫
        (exchange ℓ sq).hom = compactUnitMap ℓ f := by
  subst b g
  simp only [eqToHom_refl, NatTrans.id_app]
  erw [Category.id_comp]
  exact exchange_point ℓ sq

private lemma section_comp {C : Type*} [Category C] {F G H : C ⥤ C}
    (e : F ≅ 𝟭 C) (h : F = G) (d : G ≅ H) (s : 𝟭 C ≅ H)
    (hs : s = e.symm ≪≫ eqToIso h ≪≫ d) {M N : C} {v : G.obj M ⟶ M}
    {a : H.obj M ⟶ N} {b : N ⟶ M} {f : M ⟶ M} (hv : v = d.hom.app M ≫ a ≫ b)
    (hf : e.inv.app M ≫ (eqToHom h).app M ≫ v = f) :
    s.hom.app M ≫ a ≫ b = f := by
  subst s
  rw [hv] at hf
  simpa only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, NatTrans.comp_app, Category.assoc]
    using hf

/-- Apply horizontal pasting to a fibre square and a product presentation. -/
private lemma exchange_section {j : X ⟶ P} {p : P ⟶ T} {q : P ⟶ X} {s : point K ⟶ T}
    (sq₁ : IsPullback j (toPoint X) p s) (sq₂ : IsPullback q p (toPoint X) (toPoint T))
    {f : X ⟶ X} [IsProper f.left] (hf : j ≫ q = f) :
    (sectionIso ℓ s).hom.app (compactUnit ℓ X) ≫ (star s).map (exchange ℓ sq₂).hom ≫
      (exchange ℓ sq₁).hom = compactUnitMap ℓ f := by
  exact section_comp (M := compactUnit ℓ X) (boundedConstructibleUpperStarId _ ℓ (point K))
    (congrArg (fun r ↦ star r) (toPoint_ext (𝟙 (point K)) (s ≫ toPoint T)))
    (boundedConstructibleUpperStarComp _ ℓ s (toPoint T)) (sectionIso ℓ s) rfl
    (exchange_paste ℓ sq₁ sq₂) (exchange_point_eq ℓ (toPoint_ext _ _) hf (sq₁.paste_horiz sq₂))

private lemma evaluate_comparison {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G : D ⥤ C} (s : 𝟭 C ≅ F ⋙ G) {M : C} {N : D}
    (e e' : F.obj M ≅ N) (r : G.obj N ⟶ M)
    (hr : s.hom.app M ≫ G.map e'.hom ≫ r = 𝟙 M) {a : M ⟶ M}
    (ha : s.hom.app M ≫ G.map e.hom ≫ r = a) :
    evaluate s (e.hom ≫ e'.inv) = a := by
  have hs : s.inv.app M = G.map e'.hom ≫ r := by
    apply (cancel_epi (s.hom.app M)).mp
    rw [Iso.hom_inv_id_app]
    exact hr.symm
  rw [evaluate, Functor.map_comp, hs, Category.assoc, ← Category.assoc (G.map e'.inv),
    ← Functor.map_comp, Iso.inv_hom_id, G.map_id, Category.id_comp, ha]

private lemma evaluate_exchange {j : X ⟶ P} {p : P ⟶ T} {q r : P ⟶ X} {s : point K ⟶ T}
    (sq₁ : IsPullback j (toPoint X) p s) (sq₂ : IsPullback q p (toPoint X) (toPoint T))
    (sq₃ : IsPullback r p (toPoint X) (toPoint T)) (hr : j ≫ r = 𝟙 X)
    {f : X ⟶ X} [IsProper f.left] (hf : j ≫ q = f) :
    evaluate (sectionIso ℓ s) ((exchange ℓ sq₂).hom ≫ (exchange ℓ sq₃).inv) =
      compactUnitMap ℓ f := by
  have h := exchange_section ℓ sq₁ sq₃ hr
  rw [compactUnitMap_id] at h
  exact evaluate_comparison (M := compactUnit ℓ X) (sectionIso ℓ s)
    (exchange ℓ sq₂) (exchange ℓ sq₃) (exchange ℓ sq₁).hom h (exchange_section ℓ sq₁ sq₂ hf)

/-- Compare the product presentations given by `q` and `r`. The maps `j` and `k`
are the chosen fibre inclusions for `r`. -/
private lemma compare_sections [IsSepClosed K] [ConnectedSpace T.left]
    {p : P ⟶ T} {q r : P ⟶ X} (sq : IsPullback q p (toPoint X) (toPoint T))
    (std : IsPullback r p (toPoint X) (toPoint T))
    {s t : point K ⟶ T} {j k : X ⟶ P}
    (js : IsPullback j (toPoint X) p s) (kt : IsPullback k (toPoint X) p t)
    (hj : j ≫ r = 𝟙 X) (hk : k ≫ r = 𝟙 X)
    {f g : X ⟶ X} [IsProper f.left] [IsProper g.left] (hf : j ≫ q = f) (hg : k ≫ q = g) :
    compactUnitMap ℓ f = compactUnitMap ℓ g :=
  (evaluate_exchange ℓ js sq std hj hf).symm.trans
    ((constant_eval ℓ s t (compactUnit ℓ X) ((exchange ℓ sq).hom ≫ (exchange ℓ std).inv)).trans
      (evaluate_exchange ℓ kt sq std hk hg))

end BaseChange

end ConnectedFamily

open ConnectedFamily

/-- A connected family of automorphisms acts constantly on compactly supported cohomology. -/
theorem connectedFamily : ConnectedFamilyStatement.{u} := by
  intro ℓ _ K _ _ _ _ X T _ _ _ _ _ _ _ h hh s t f g hf hg i
  have prodSq : IsPullback (fst T X).left (snd T X).left T.hom X.hom :=
    Over.isPullback_of_binaryFan_isLimit _ (tensorProductIsBinaryProduct T X)
  have : LocallyOfFiniteType (fst T X).left :=
    MorphismProperty.of_isPullback prodSq.flip inferInstance
  have : QuasiCompact (fst T X).left :=
    MorphismProperty.of_isPullback prodSq.flip inferInstance
  have : IsSeparated (fst T X).left :=
    MorphismProperty.of_isPullback prodSq.flip inferInstance
  have : LocallyOfFiniteType (T ⊗ X).hom := by rw [← Over.w (fst T X)]; infer_instance
  have : QuasiCompact (T ⊗ X).hom := by rw [← Over.w (fst T X)]; infer_instance
  have : IsSeparated (T ⊗ X).hom := by rw [← Over.w (fst T X)]; infer_instance
  have std : IsPullback (snd T X) (fst T X) (toPoint X) (toPoint T) :=
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct T X) (isTerminalPoint K)).flip
  have sq : IsPullback (h.hom ≫ snd T X) (fst T X) (toPoint X) (toPoint T) := by
    refine std.of_iso h.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) ?_
      (by simp) (by simp)
    simp only [Iso.refl_hom, Iso.symm_hom, Category.comp_id]
    rw [← cancel_epi h.hom, hh, Iso.hom_inv_id_assoc]
  have sec (z : point K ⟶ T) :
      IsPullback (familyInclusion X z) (toPoint X) (fst T X) z := by
    refine IsPullback.of_right ?_ ?_ std
    · rw [show familyInclusion X z ≫ snd T X = 𝟙 X by simp [familyInclusion],
        toPoint_ext (z ≫ toPoint T) (𝟙 _)]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    · rw [familyInclusion, lift_fst, toPoint_ext (toUnit X) (toPoint X)]
  have heq : compactUnitMap ℓ f.hom = compactUnitMap ℓ g.hom := by
    refine compare_sections ℓ sq std (sec s) (sec t) (by simp [familyInclusion])
      (by simp [familyInclusion]) ?_ ?_
    · rw [← Category.assoc, hf]
      simp [familyInclusion]
    · rw [← Category.assoc, hg]
      simp [familyInclusion]
  unfold compactMap
  rw [heq]

end Langlands.Ngo.Counting
