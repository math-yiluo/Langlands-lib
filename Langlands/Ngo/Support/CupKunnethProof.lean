import Langlands.Ngo.Support.CupKunneth
import Langlands.CategoryTheory.ShiftedGeneratorsProof
import WeilConjectures.CategoryTheory.Adjunction.KunnethNatTransRestriction
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.Proper
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarUnitCoherence
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LowerShriekShift

/-! # Künneth expansions by proper base change -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.CategoryTheory

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

namespace CupKunneth

open ShiftedEnd

section Point

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ i : ℤ, (shiftFunctor C i).Additive] (A : C)

lemma bijective_degreeZero (hv : ∀ n : ℤ, n ≠ 0 → Subsingleton (ShiftedHom A A n)) :
    Function.Bijective (degreeZero A) := by
  constructor
  · intro x y h
    apply End.ext
    apply (ShiftedHom.homEquiv 0 (rfl : (0 : ℤ) = 0)).injective
    exact DirectSum.of_injective (β := fun n : ℤ => ShiftedHom A A n) 0 h
  · intro x
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of n x =>
      by_cases hn : n = 0
      · subst n
        obtain ⟨y, rfl⟩ := (ShiftedHom.homEquiv 0 rfl).surjective x
        exact ⟨.of y, rfl⟩
      · rw [(hv n hn).elim x 0, map_zero]
        exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ _ _⟩

end Point

section Square

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [HasShift C ℤ] [HasShift D ℤ] [HasShift C' ℤ] [HasShift D' ℤ]
  {F : C ⥤ D} {F' : C' ⥤ D'} {U : C ⥤ C'} {V : D ⥤ D'}
  [F.CommShift ℤ] [F'.CommShift ℤ] [U.CommShift ℤ] [V.CommShift ℤ]
  (β : U ⋙ F' ≅ F ⋙ V) [NatTrans.CommShift β.hom ℤ]
  {A P : C} {B : D} {A' : C'} {B' : D'}
  (e : F.obj A ≅ B) (e' : F'.obj A' ≅ B') (f : U.obj A ≅ A') (g : V.obj B ≅ B')

/-- Pull an inverse shift isomorphism to the second base. -/
def pullShiftIso (U : C ⥤ C') [U.CommShift ℤ] (f : U.obj A ≅ A') {d : ℤ} (a : A ≅ P⟦d⟧) :
    A' ≅ (U.obj P) ⟦d⟧ :=
  f.symm ≪≫ U.mapIso a ≪≫ (U.commShiftIso d).app P

lemma pull_generator (hu : β.hom.app A ≫ V.map e.hom ≫ g.hom = F'.map f.hom ≫ e'.hom)
    {d : ℤ} (a : A ≅ P⟦d⟧) (t : F.obj P ⟶ B) :
    g.inv ≫ (generator F e a t).map V ≫ g.hom⟦d⟧' =
      generator F' e' (pullShiftIso U f a) (β.hom.app P ≫ V.map t ≫ g.hom) := by
  have he : g.inv ≫ V.map e.inv = e'.inv ≫ F'.map f.inv ≫ β.hom.app A := by
    rw [← cancel_mono (V.map e.hom ≫ g.hom)]
    simp only [Category.assoc, hu, ← V.map_comp_assoc, ← F'.map_comp_assoc, Iso.inv_hom_id]
    rw [V.map_id, F'.map_id, Category.id_comp, Category.id_comp, Iso.inv_hom_id, Iso.inv_hom_id]
  have ha := ShiftedHom.map_naturality (a := d) a.hom β.hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map, ShiftedHom.comp_map] at ha
  rw [ShiftedHom.map, Category.assoc]
  change g.inv ≫ V.map (e.inv ≫ ShiftedHom.map (a := d) a.hom F ≫ t⟦d⟧') ≫
    (V.commShiftIso d).hom.app B ≫ g.hom⟦d⟧' = _
  simp only [Functor.map_comp, Category.assoc, Functor.commShiftIso_hom_naturality_assoc]
  rw [← Category.assoc, he]
  have ha' := reassoc_of% ha
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc] at ha'
  simp only [generator, pullShiftIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.app_hom, ShiftedHom.map, Functor.map_comp, Category.assoc, ha']

variable [Preadditive C] [Preadditive D] [Preadditive C'] [Preadditive D']
  [∀ i : ℤ, (shiftFunctor C i).Additive] [∀ i : ℤ, (shiftFunctor D i).Additive]
  [∀ i : ℤ, (shiftFunctor C' i).Additive] [∀ i : ℤ, (shiftFunctor D' i).Additive]
  [U.Additive] [V.Additive] [F'.Additive]
  {G : D ⥤ C} {G' : D' ⥤ C'} (adj : F ⊣ G) (adj' : F' ⊣ G')

omit [∀ i : ℤ, (shiftFunctor C i).Additive] in
lemma baseChange (hu : β.hom.app A ≫ V.map e.hom ≫ g.hom = F'.map f.hom ≫ e'.hom)
    [IsIso (Adjunction.exchangeRight adj adj' β)]
    {I : Type*} [Fintype I] (P : I → C) (d : I → ℤ) (a : ∀ j, A ≅ (P j) ⟦d j⟧)
    (s : ∀ j, P j ⟶ G.obj B) (p : ∀ j, G.obj B ⟶ P j)
    (ht : (∑ j, p j ≫ s j) = 𝟙 (G.obj B)) (hi : ∀ j, s j ≫ p j = 𝟙 _)
    (hz : ∀ j k, j ≠ k → s j ≫ p k = 0) :
    Function.Bijective (fun y : I → ShiftedEnd A' =>
      ∑ j, ShiftedEnd.map V g (incl B (d j)
        (generator F e (a j) ((adj.homEquiv _ _).symm (s j)))) * ShiftedEnd.map F' e' (y j)) := by
  let r : U.obj (G.obj B) ≅ G'.obj B' :=
    asIso ((Adjunction.exchangeRight adj adj' β).app B) ≪≫ G'.mapIso g
  let s' (j : I) := U.map (s j) ≫ r.hom
  let p' (j : I) := r.inv ≫ U.map (p j)
  have ht' : (∑ j, p' j ≫ s' j) = 𝟙 (G'.obj B') := by
    simp only [s', p', Category.assoc, ← U.map_comp_assoc, ← Preadditive.comp_sum,
      ← Preadditive.sum_comp, ← U.map_sum, ht, U.map_id, Category.id_comp, Iso.inv_hom_id]
  have hi' (j : I) : s' j ≫ p' j = 𝟙 _ := by
    simp only [s', p', Category.assoc, Iso.hom_inv_id_assoc, ← U.map_comp, hi, U.map_id]
  have hz' (j k : I) (h : j ≠ k) : s' j ≫ p' k = 0 := by
    simp only [s', p', Category.assoc, Iso.hom_inv_id_assoc, ← U.map_comp, hz j k h, U.map_zero]
  have hgen (j : I) : ShiftedEnd.map V g (incl B (d j)
      (generator F e (a j) ((adj.homEquiv _ _).symm (s j)))) =
      incl B' (d j) (generator F' e' (pullShiftIso U f (a j))
        ((adj'.homEquiv _ _).symm (s' j))) := by
    have hs := Adjunction.homEquiv_symm_map_homEquiv_comp_exchangeRight_app adj adj' β
      ((adj.homEquiv _ _).symm (s j))
    rw [Equiv.apply_symm_apply] at hs
    have hs' : (adj'.homEquiv _ _).symm (s' j) =
        β.hom.app (P j) ≫ V.map ((adj.homEquiv _ _).symm (s j)) ≫ g.hom := by
      change (adj'.homEquiv _ _).symm (U.map (s j) ≫
        (Adjunction.exchangeRight adj adj' β).app B ≫ G'.map g.hom) = _
      rw [← Category.assoc, Adjunction.homEquiv_naturality_right_symm, hs, Category.assoc]
    rw [map_incl, pull_generator β e e' f g hu, hs']
  simp only [hgen]
  exact shiftedGenerators C' A' D' B' F' G' adj' e' I (fun j => U.obj (P j)) d
    (fun j => pullShiftIso U f (a j)) s' p' ht' hi' hz'

end Square

lemma changeCoefficients {I R S T : Type*} [Fintype I] [AddCommMonoid T] [Mul T]
    (b : I → T) (φ : S → T) (σ : R → S)
    (h : Function.Bijective (fun y : I → S => ∑ j, b j * φ (y j)))
    (hs : Function.Bijective σ) :
    Function.Bijective (fun y : I → R => ∑ j, b j * φ (σ (y j))) :=
  h.comp (Equiv.piCongrRight (fun _ : I => Equiv.ofBijective σ hs)).bijective

section Geometry

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [Fact (ringChar K).Prime]
  [Fact (ringChar K ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "U" => boundedConstructibleUpperStar Λ ℓ
local notation "S" => boundedConstructibleLowerStar ℓ
local notation "J" => boundedConstructibleUpperStarLowerStarAdjunction ℓ

variable (K) in
lemma point_bijective [IsSepClosed K] :
    Function.Bijective (fun c : PadicAlgCl ℓ =>
      degreeZero (𝟙_ (Db ℓ (point K).left)) (padicAlgClUnitEndRingHom ℓ (point K) c)) := by
  refine (bijective_degreeZero _ ?_).comp (bijective_padicAlgClUnitEndRingHom_point ℓ K)
  intro n hn
  have := subsingleton_hom_shift_unit_point ℓ K 0 n (Ne.symm hn)
  exact (Iso.homCongr ((shiftFunctorZero (Db ℓ (point K).left) ℤ).symm.app (𝟙_ _))
    (Iso.refl _)).subsingleton

variable {X : Over (Spec (.of K))} [IsProper X.hom]
  {Y Z : Over (Spec (.of K))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
  [IsSeparated Y.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

lemma unit_eq (a b : Z ⟶ point K) (h : a = b) :
    eqToHom (congrArg (fun r => (U r).obj (𝟙_ _)) h) ≫ (Functor.Monoidal.εIso (U b)).inv =
      (Functor.Monoidal.εIso (U a)).inv := by
  subst b
  exact Category.id_comp _

-- Use the same tensor unit as `εIso` in the comparison at the point.
attribute [-instance] ObjectProperty.instMonoidalCategoryStructFullSubcategory in
lemma unit_square (p : Z ⟶ X) (q : Z ⟶ Y) (sq : IsPullback p q (toPoint X) (toPoint Y)) :
    (boundedConstructiblePullbackSquareComparison Λ ℓ sq.toCommSq).hom.app (𝟙_ _) ≫
        (U p).map (Functor.Monoidal.εIso (U (toPoint X))).symm.hom ≫
          (Functor.Monoidal.εIso (U p)).symm.hom =
      (U q).map (Functor.Monoidal.εIso (U (toPoint Y))).symm.hom ≫
        (Functor.Monoidal.εIso (U q)).symm.hom := by
  simp only [Iso.symm_hom]
  rw [boundedConstructiblePullbackSquareComparison_hom_app, Category.assoc, Category.assoc,
    boundedConstructibleUpperStarComp_hom_app_unit,
    unit_eq ℓ (q ≫ toPoint Y) (p ≫ toPoint X) sq.w.symm,
    ← boundedConstructibleUpperStarComp_hom_app_unit ℓ q (toPoint Y), Iso.inv_hom_id_app_assoc]

lemma exchange (p : Z ⟶ X) (q : Z ⟶ Y) (sq : IsPullback p q (toPoint X) (toPoint Y)) :
    IsIso (Adjunction.exchangeRight (J (toPoint X)) (J q)
      (boundedConstructiblePullbackSquareComparison Λ ℓ sq.toCommSq)) := by
  let : IsProper (toPoint X).left := by rw [toPoint_left]; infer_instance
  rw [← boundedConstructibleBaseChange_eq_exchangeRight]
  exact isIso_boundedConstructibleBaseChange_of_isProper_padicAlgCl ℓ sq

lemma pull_expansion (p : Z ⟶ X) (q : Z ⟶ Y) (sq : IsPullback p q (toPoint X) (toPoint Y))
    {I : Type} [Fintype I] (P : I → Db ℓ (point K).left) (d : I → ℤ)
    (a : ∀ j, 𝟙_ (Db ℓ (point K).left) ≅ (P j) ⟦d j⟧)
    (s : ∀ j, P j ⟶ (S (toPoint X)).obj (𝟙_ (Db ℓ X.left)))
    (r : ∀ j, (S (toPoint X)).obj (𝟙_ (Db ℓ X.left)) ⟶ P j)
    (ht : (∑ j, r j ≫ s j) = 𝟙 _) (hi : ∀ j, s j ≫ r j = 𝟙 _)
    (hz : ∀ j k, j ≠ k → s j ≫ r k = 0) :
    Function.Bijective (fun y : I → cupRing ℓ Y =>
      ∑ j, cupPullback ℓ p (incl (𝟙_ (Db ℓ X.left)) (d j)
        (generator (U (toPoint X)) (Functor.Monoidal.εIso _).symm (a j)
          (((J (toPoint X)).homEquiv _ _).symm (s j)))) *
            cupPullback ℓ q (y j)) := by
  have := exchange ℓ p q sq
  exact baseChange (F := U (toPoint X)) (F' := U q) (V := U p)
    (boundedConstructiblePullbackSquareComparison Λ ℓ sq.toCommSq)
    (Functor.Monoidal.εIso _).symm (Functor.Monoidal.εIso _).symm
    (Functor.Monoidal.εIso _).symm (Functor.Monoidal.εIso _).symm
    (J (toPoint X)) (J q) (unit_square ℓ p q sq) P d a s r ht hi hz

end Geometry

end CupKunneth

open CupKunneth ShiftedEnd

set_option maxHeartbeats 800000 in
theorem cupKunneth : CupKunnethStatement.{u} := by
  intro ℓ _ K _ _ _ _ X _
  let Λ := Profinite.padicAlgClRingObj ℓ
  let F := boundedConstructibleUpperStar Λ ℓ (toPoint X)
  let G := boundedConstructibleLowerStar ℓ (toPoint X)
  let adj := boundedConstructibleUpperStarLowerStarAdjunction ℓ (toPoint X)
  let A := 𝟙_ (Db ℓ (point K).left)
  let B := 𝟙_ (Db ℓ X.left)
  let e := (Functor.Monoidal.εIso F).symm
  let D : ShiftDecomposition A (G.obj B) := (nonempty_shiftDecomposition_point ℓ K (G.obj B)).some
  let P (j : D.ι) := A⟦D.deg j⟧
  let d (j : D.ι) := -D.deg j
  let a (j : D.ι) : A ≅ (P j) ⟦d j⟧ :=
    (shiftFunctorCompIsoId _ (D.deg j) (d j) (add_neg_cancel _)).symm.app A
  let x (j : D.ι) := generator F e (a j) ((adj.homEquiv _ _).symm (D.incl j))
  refine ⟨D.ι, D.fintype, d, x, ?_, ?_⟩
  · as_aux_lemma =>
    have he := shiftedGenerators _ A _ B F G adj e D.ι P d a D.incl D.proj D.total
      D.incl_proj_self D.incl_proj_of_ne
    have ht := changeCoefficients (fun j => incl B (d j) (x j)) (cupPullback ℓ (toPoint X)) _
      he (point_bijective ℓ K)
    simp only [cupScalar, RingHom.comp_apply]
    exact ht
  · intro Y Z _ _ _ _ _ _ p q sq
    exact pull_expansion ℓ p q sq P d a D.incl D.proj D.total D.incl_proj_self D.incl_proj_of_ne

end Langlands.Ngo.Support
