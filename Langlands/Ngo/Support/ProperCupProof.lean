import Langlands.Ngo.Support.ProperCup
import Langlands.CategoryTheory.ShiftedEndProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarUnitCoherence

/-! # Comparing shifted composition with proper pullback -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

namespace ProperCup

section

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
  {X : C} {Y : D} (F : C ⥤ D) [F.CommShift ℤ] (e : F.obj X ≅ Y)

/-- Under the shift adjunction, the class `x` becomes this morphism. -/
def down {i : ℤ} (x : ShiftedHom X X i) : X⟦-i⟧ ⟶ X :=
  x⟦-i⟧' ≫ (shiftFunctorCompIsoId C i (-i) (add_neg_cancel i)).hom.app X

lemma down_map (i : ℤ) (x : ShiftedHom X X i) :
    (F.commShiftIso (-i)).hom.app X ≫ e.hom⟦-i⟧' ≫
      down (i := i) (e.inv ≫ x.map F ≫ e.hom⟦i⟧') = F.map (down x) ≫ e.hom := by
  have he : e.hom⟦i⟧'⟦-i⟧' ≫
      (shiftFunctorCompIsoId D i (-i) (add_neg_cancel i)).hom.app Y =
      (shiftFunctorCompIsoId D i (-i) (add_neg_cancel i)).hom.app (F.obj X) ≫ e.hom :=
    (shiftFunctorCompIsoId D i (-i) (add_neg_cancel i)).hom.naturality e.hom
  simp only [down, ShiftedHom.map, Functor.map_comp, Category.assoc, he,
    F.map_shiftFunctorCompIsoId_hom_app, F.commShiftIso_hom_naturality_assoc]
  rw [← (shiftFunctor D (-i)).map_comp_assoc, Iso.hom_inv_id,
    (shiftFunctor D (-i)).map_id, Category.id_comp]

variable {E : Type*} [Category* E] [HasShift E ℤ] {Z : E}

/-- Move the shifted class to the source before or after a second pullback. -/
lemma down_comp (G : D ⥤ E) [G.CommShift ℤ] (d : G.obj Y ≅ Z)
    (H : C ⥤ E) [H.CommShift ℤ] (t : H.obj X ≅ Z)
    (τ : H ≅ F ⋙ G) [NatTrans.CommShift τ.hom ℤ]
    (ht : τ.hom.app X ≫ G.map e.hom ≫ d.hom = t.hom) (i : ℤ) (x : ShiftedHom Y Y i) :
    (H.commShiftIso (-i)).hom.app X ≫ t.hom⟦-i⟧' ≫
        down (i := i) (d.inv ≫ x.map G ≫ d.hom⟦i⟧') =
      τ.hom.app (X⟦-i⟧) ≫
        G.map ((F.commShiftIso (-i)).hom.app X ≫ e.hom⟦-i⟧' ≫ down x) ≫ d.hom := by
  rw [← ht]
  simp only [Functor.map_comp, Category.assoc, τ.hom.shift_app_comm_assoc,
    Functor.commShiftIso_comp_hom_app]
  rw [← G.commShiftIso_hom_naturality_assoc, down_map G d i x]

variable [Preadditive C] [Preadditive D] [∀ i : ℤ, (shiftFunctor C i).Additive]
  [∀ i : ℤ, (shiftFunctor D i).Additive] [F.Additive]

lemma map_eq (G : C ⥤ D) [G.Additive] [G.CommShift ℤ] (d : G.obj X ≅ Y)
    (τ : F ≅ G) [NatTrans.CommShift τ.hom ℤ] (h : τ.hom.app X ≫ d.hom = e.hom) :
    ShiftedEnd.map F e = ShiftedEnd.map G d := by
  have he : τ.app X ≪≫ d = e := Iso.ext h
  rw [← he]
  exact ShiftedEnd.map_iso G d F τ.symm

end

section

variable {C D E : Type*} [Category C] [Category D] [Category E]
  {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} {R S : D ⥤ C} {R' S' : E ⥤ D} {R'' S'' : E ⥤ C}

/-- Transport adjunction across the comparison of the two direct images. -/
lemma transpose_comp (a : F ⊣ R) (b : G ⊣ R') (c : H ⊣ R'')
    (p : S ≅ R) (q : S' ≅ R') (r : S'' ≅ R'') (τ : H ≅ F ⋙ G)
    (ρ : R' ⋙ R ≅ R'') (σ : S'' ≅ S' ⋙ S)
    (ha : ∀ A, c.unit.app A ≫ ρ.inv.app (H.obj A) =
      a.unit.app A ≫ R.map (b.unit.app (F.obj A)) ≫ R.map (R'.map (τ.inv.app A)))
    (hp : ∀ T, σ.hom.app T ≫ p.hom.app (S'.obj T) ≫ R.map (q.hom.app T) =
      r.hom.app T ≫ ρ.inv.app T)
    {A : C} {B : D} {T : E} (x : F.obj A ⟶ B) (y : G.obj B ⟶ T)
    (z : H.obj A ⟶ T) (hz : z = τ.hom.app A ≫ G.map x ≫ y) :
    (c.ofNatIsoRight r.symm).homEquiv _ _ z =
      (a.ofNatIsoRight p.symm).homEquiv _ _ x ≫
        S.map ((b.ofNatIsoRight q.symm).homEquiv _ _ y) ≫ σ.inv.app T := by
  have hu := compactPullback_comp_aux a b c p q r τ ρ σ
    (S.rightUnitor) σ.symm (S''.rightUnitor) ha hp (by intro; simp) A
  simp only [Functor.id_map, Functor.rightUnitor_hom_app, Functor.id_obj, Category.comp_id,
    Iso.symm_hom, Category.assoc] at hu
  let b' := b.ofNatIsoRight q.symm
  have he : (c.ofNatIsoRight r.symm).unit.app A =
      (a.ofNatIsoRight p.symm).unit.app A ≫ S.map (b'.unit.app (F.obj A)) ≫
        σ.inv.app _ ≫ S''.map (τ.inv.app A) := by
    simpa only [b', Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
      Iso.symm_hom, Functor.map_comp, Category.assoc] using hu
  rw [Adjunction.homEquiv_unit, he, hz, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    S.map_comp]
  simp only [Category.assoc, ← S''.map_comp, Iso.inv_hom_id_app_assoc]
  rw [← σ.inv.naturality]
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
  have hb : x ≫ b'.unit.app B = b'.unit.app _ ≫ S'.map (G.map x) := b'.unit.naturality x
  rw [← S.map_comp_assoc, ← hb, S.map_comp, Category.assoc]

end

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [Fact (ringChar K).Prime]
  [Fact (ringChar K ≠ ℓ)]

section

variable {X Y Z : Over (Spec (.of K))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

variable (X) in
lemma cupPullback_id : cupPullback ℓ (𝟙 X) = RingHom.id (cupRing ℓ X) := by
  refine Eq.trans ?_ (ShiftedEnd.map_id (𝟙_ (Db ℓ X.left)))
  exact map_eq _ _ _ _ (boundedConstructibleUpperStarId (Profinite.padicAlgClRingObj ℓ) ℓ X)
    ((Category.comp_id _).trans (boundedConstructibleUpperStarId_hom_app_unit ℓ X))

lemma cupPullback_incl (h : Y ⟶ X) (i : ℤ) (x : cupGroup ℓ X i) :
    cupPullback ℓ h (ShiftedEnd.incl (𝟙_ (Db ℓ X.left)) i x) =
      ShiftedEnd.incl (𝟙_ (Db ℓ Y.left)) i (cupMap ℓ i h x) :=
  ShiftedEnd.map_incl _ _ _ _

lemma cupPullback_comp (h : Y ⟶ X) (g : Z ⟶ Y) :
    cupPullback ℓ (g ≫ h) = (cupPullback ℓ g).comp (cupPullback ℓ h) := by
  unfold cupPullback
  rw [← ShiftedEnd.map_comp]
  exact map_eq _ _ _ _ (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ g h)
    (boundedConstructibleUpperStarComp_hom_app_unit ℓ g h)

end

section

variable {X Y : Over (Spec (.of K))} [IsProper X.hom] [IsProper Y.hom]

local notation "U" => boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
local notation "S" => boundedConstructibleLowerShriek ℓ
local notation "J" => boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ

/-- The morphism to which one applies proper adjunction. -/
def pullClass (a : X ⟶ point K) (i : ℤ) (x : cupGroup ℓ X i) :
    (U a).obj ((𝟙_ (Db ℓ (point K).left)) ⟦-i⟧) ⟶ 𝟙_ (Db ℓ X.left) :=
  ((U a).commShiftIso (-i)).hom.app (𝟙_ _) ≫
    (Functor.Monoidal.εIso (U a)).inv⟦-i⟧' ≫ down x

/-- The compactly supported class in the bounded constructible category. -/
def adjClass (a : X ⟶ point K) [IsProper a.left] (i : ℤ) (x : cupGroup ℓ X i) :
    (𝟙_ (Db ℓ (point K).left)) ⟦-i⟧ ⟶ (S a).obj (𝟙_ (Db ℓ X.left)) :=
  (J a).homEquiv _ _ (pullClass ℓ a i x)

lemma pullClass_comp (a : X ⟶ point K) (h : Y ⟶ X) (i : ℤ) (x : cupGroup ℓ X i) :
    pullClass ℓ (h ≫ a) i (cupMap ℓ i h x) =
      (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ h a).hom.app
        ((𝟙_ (Db ℓ (point K).left)) ⟦-i⟧) ≫
      (U h).map (pullClass ℓ a i x) ≫ (Functor.Monoidal.εIso (U h)).inv :=
  down_comp (U a) (Functor.Monoidal.εIso (U a)).symm
    (U h) (Functor.Monoidal.εIso (U h)).symm (U (h ≫ a))
    (Functor.Monoidal.εIso (U (h ≫ a))).symm
    (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ h a)
    (boundedConstructibleUpperStarComp_hom_app_unit ℓ h a) i x

set_option maxHeartbeats 1000000 in
lemma adjClass_comp (a : X ⟶ point K) [IsProper a.left] (h : Y ⟶ X)
    [IsProper h.left] [IsProper (h ≫ a).left] (i : ℤ) (x : cupGroup ℓ X i) :
    adjClass ℓ (h ≫ a) i (cupMap ℓ i h x) =
      adjClass ℓ a i x ≫
        (S a).map ((J h).homEquiv (𝟙_ (Db ℓ X.left)) (𝟙_ (Db ℓ Y.left))
          (Functor.Monoidal.εIso (U h)).inv) ≫
        (boundedConstructibleLowerShriekComp_padicAlgCl ℓ h a).inv.app (𝟙_ _) := by
  refine transpose_comp (boundedConstructibleUpperStarLowerStarAdjunction ℓ a)
    (boundedConstructibleUpperStarLowerStarAdjunction ℓ h)
    (boundedConstructibleUpperStarLowerStarAdjunction ℓ (h ≫ a))
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ a)
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ h)
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (h ≫ a))
    (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ h a)
    (boundedConstructibleLowerStarComp ℓ h a)
    (boundedConstructibleLowerShriekComp_padicAlgCl ℓ h a) ?_
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl_comp ℓ h a)
    (pullClass ℓ a i x) (Functor.Monoidal.εIso (U h)).inv
    (pullClass ℓ (h ≫ a) i (cupMap ℓ i h x))
    (pullClass_comp ℓ a h i x)
  intro M
  have hu := unit_conjugateEquiv
    (boundedConstructibleUpperStarLowerStarAdjunction ℓ (h ≫ a))
    ((boundedConstructibleUpperStarLowerStarAdjunction ℓ a).comp
      (boundedConstructibleUpperStarLowerStarAdjunction ℓ h))
    (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ h a).inv M
  rw [Adjunction.comp_unit_app, Category.assoc] at hu
  exact hu

lemma adjClass_congr (a b : X ⟶ point K) (hab : a = b) [IsProper a.left] [IsProper b.left]
    (i : ℤ) (x : cupGroup ℓ X i) :
    adjClass ℓ b i x = adjClass ℓ a i x ≫ eqToHom (by rw [hab]) := by
  subst b
  simp

lemma compactUnitMap_eq (h : Y ⟶ X) [IsProper h.left] :
    compactUnitMap ℓ h =
      (S (toPoint X)).map ((J h).homEquiv (𝟙_ (Db ℓ X.left)) (𝟙_ (Db ℓ Y.left))
        (Functor.Monoidal.εIso (U h)).inv) ≫
      (boundedConstructibleLowerShriekCompToPoint ℓ h).hom.app (𝟙_ _) := by
  unfold compactUnitMap compactUnit
  rw [compactPullback_app, Category.assoc, Category.assoc,
    ← (boundedConstructibleLowerShriekCompToPoint ℓ h).hom.naturality]
  simp only [Adjunction.homEquiv_unit, boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl,
    Adjunction.ofNatIsoRight_unit, Iso.symm_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.comp_map, Functor.map_comp, Category.assoc]

local instance properPoint (X : Over (Spec (.of K))) [IsProper X.hom] :
    IsProper (toPoint X).left := by rw [toPoint_left]; infer_instance

lemma adjClass_naturality (h : Y ⟶ X) [IsProper h.left] (i : ℤ) (x : cupGroup ℓ X i) :
    adjClass ℓ (toPoint Y) i (cupMap ℓ i h x) =
      adjClass ℓ (toPoint X) i x ≫ compactUnitMap ℓ h := by
  let : IsProper (h ≫ toPoint X).left := by rw [comp_toPoint]; infer_instance
  rw [adjClass_congr ℓ _ _ (comp_toPoint h), adjClass_comp, compactUnitMap_eq,
    boundedConstructibleLowerShriekCompToPoint_hom_app, Category.assoc, Category.assoc]
  rfl

omit [Fact (ringChar K).Prime] in
lemma cupShift_eq (i : ℤ) (x : cupGroup ℓ X i) : cupShift ℓ X i x = down x := by
  rfl

lemma compare (i : ℤ) (x : cupGroup ℓ X i) :
    gradedHomHom ℓ K (properCupEquiv ℓ X i x) =
      ((ProEtale.boundedConstructible (coeff ℓ (point K).left)).ι.commShiftIso (-i)).inv.app
        (𝟙_ _) ≫ (adjClass ℓ (toPoint X) i x).hom := by
  change _ ≫ ((J (toPoint X)).homEquiv _ _
    ((cupSource ℓ X i).hom ≫ cupShift ℓ X i x ≫ 𝟙 _)).hom = _
  rw [Category.comp_id, cupShift_eq, cupSource, Iso.trans_hom, Category.assoc]
  rfl

theorem naturality (h : Y ⟶ X) [IsProper h.left] (i : ℤ) (x : cupGroup ℓ X i) :
    properCupEquiv ℓ Y i (cupMap ℓ i h x) = compactMap ℓ i h (properCupEquiv ℓ X i x) := by
  change gradedHomHom ℓ K (properCupEquiv ℓ Y i (cupMap ℓ i h x)) =
    gradedHomHom ℓ K (properCupEquiv ℓ X i x) ≫ (compactUnitMap ℓ h).hom
  rw [compare, compare, adjClass_naturality]
  exact (Category.assoc _ (adjClass ℓ (toPoint X) i x).hom (compactUnitMap ℓ h).hom).symm

end

end ProperCup

theorem properCup : ProperCupStatement.{u} := by
  intro ℓ _ K _ _ _
  constructor
  · intro X _ _ _
    refine ⟨ProperCup.cupPullback_id ℓ X, ?_⟩
    intro Y _ _ _ h
    refine ⟨ProperCup.cupPullback_incl ℓ h, ?_⟩
    intro Z _ _ _ g
    exact ProperCup.cupPullback_comp ℓ h g
  · intro X Y _ _ h _ i x
    exact ProperCup.naturality ℓ h i x

end Langlands.Ngo.Support
