import Langlands.Ngo.ToralDilation
import Langlands.GroupScheme.AffineGmAction
import Langlands.AlgebraicGeometry.AffinePointGluing
import Langlands.GroupScheme.SchemeActionOfPointLaws

/-! # Homotheties on the toral quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.GmCoordinateAction
open Langlands.AlgebraicGeometry.AffinePoints
open scoped CategoryTheory.MonObj

universe u v w

namespace Langlands.Ngo
namespace ToralDilation

section Laurent

variable {R : CommRingCat.{u}} {B C D : CommAlgCat.{u} R}

private theorem coefficientMap_injective (i : D ⟶ B) (hi : Function.Injective i.hom) :
    Function.Injective (coefficientMap i).hom := by
  intro p q h
  apply AddMonoidAlgebra.coeff_injective
  ext1 n
  apply hi
  rw [← coefficientMap_coeff, ← coefficientMap_coeff, h]

private theorem evaluate_comp (x : B ⟶ C) (t : Cˣ) (f : C ⟶ D) :
    evaluate x t ≫ f = evaluate (x ≫ f) (Units.map f.hom.toRingHom.toMonoidHom t) := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro p
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | single n b =>
    change f.hom ((evaluate x t).hom (AddMonoidAlgebra.single n b)) = _
    rw [evaluate_single, evaluate_single, map_mul, ← map_zpow]
    rfl

private theorem diagonal_evaluate (x : B ⟶ C) (t s : Cˣ) :
    diagonalMap B ≫ evaluate (evaluate x s) t = evaluate x (t * s) := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro p
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | single n b =>
    change (evaluate (evaluate x s) t).hom ((diagonalMap B).hom
      (AddMonoidAlgebra.single n b)) = _
    rw [diagonalMap_single, evaluate_single, evaluate_single, evaluate_single, mul_zpow,
      Units.val_mul, mul_assoc, mul_comm (s ^ n : Cˣ).val]

private def actionOfCoaction (ρ : D ⟶ laurentAlgebra D)
    (h1 : ρ ≫ evaluate (𝟙 D) 1 = 𝟙 D)
    (hcoeff : ∀ (d : D) (n : ℤ), ρ.hom ((ρ.hom d).coeff n) =
      AddMonoidAlgebra.single n ((ρ.hom d).coeff n)) : GmCoordinateAction.Action D where
  act t x := ρ ≫ evaluate x t
  one {C} x := by
    have h := congrArg (fun f : D ⟶ D => f ≫ x) h1
    simpa only [Category.assoc, evaluate_comp, Category.id_comp, map_one] using h
  mul {C} t s x := by
    have h : ρ ≫ coefficientMap ρ = ρ ≫ diagonalMap D := by
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro d
      apply AddMonoidAlgebra.coeff_injective
      ext1 n
      change ((coefficientMap ρ).hom (ρ.hom d)).coeff n =
        ((diagonalMap D).hom (ρ.hom d)).coeff n
      rw [coefficientMap_coeff, diagonalMap_coeff, hcoeff]
    rw [← diagonal_evaluate, ← Category.assoc, ← h, Category.assoc, coefficientMap_evaluate]
  naturality {C E} f t x := by rw [Category.assoc, evaluate_comp]

/-- A coaction with coefficients in a subalgebra descends to that subalgebra. -/
private theorem restrictAction (a : GmCoordinateAction.Action B) (i : D ⟶ B)
    (hi : Function.Injective i.hom)
    (hs : ∀ (d : D) (n : ℤ), ((coaction a).hom (i.hom d)).coeff n ∈ Set.range i.hom) :
    ∃ b : GmCoordinateAction.Action D, ∀ {C : CommAlgCat.{u} R} (t : Cˣ) (x : B ⟶ C),
      i ≫ a.act t x = b.act t (i ≫ x) := by
  have hr : ∀ d, (i ≫ coaction a).hom d ∈ (coefficientMap i).hom.range := by
    intro d
    choose y hy using hs d
    let p := (coaction a).hom (i.hom d)
    refine ⟨∑ n ∈ p.coeff.support, AddMonoidAlgebra.single n (y n), ?_⟩
    change (coefficientMap i).hom (∑ n ∈ p.coeff.support, AddMonoidAlgebra.single n (y n)) = p
    rw [map_sum]
    refine Eq.trans ?_ (AddMonoidAlgebra.sum_coeff_single p)
    refine Finset.sum_congr rfl fun n _ => ?_
    exact (coefficientMap_single i n (y n)).trans (congrArg (AddMonoidAlgebra.single n) (hy n))
  let e := AlgEquiv.ofInjective _ (coefficientMap_injective i hi)
  let ρ : D ⟶ laurentAlgebra D := CommAlgCat.ofHom
    (e.symm.toAlgHom.comp ((i ≫ coaction a).hom.codRestrict _ hr))
  have he : ρ ≫ coefficientMap i = i ≫ coaction a := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro d
    exact congrArg Subtype.val (e.apply_symm_apply ((i ≫ coaction a).hom.codRestrict _ hr d))
  have hact : ∀ {C : CommAlgCat.{u} R} (t : Cˣ) (x : B ⟶ C),
      i ≫ a.act t x = ρ ≫ evaluate (i ≫ x) t := by
    intro C t x
    rw [act_eq_coaction_evaluate, ← Category.assoc, ← he, Category.assoc,
      coefficientMap_evaluate]
  have h1 : ρ ≫ evaluate (𝟙 D) 1 = 𝟙 D := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro d
    apply hi
    have h : (ρ ≫ evaluate (𝟙 D) 1) ≫ i = 𝟙 D ≫ i := by
      rw [Category.assoc, evaluate_comp, map_one, Category.id_comp,
        ← Category.comp_id i, ← hact, a.one]
    exact congrArg (fun f : D ⟶ B => f.hom d) h
  have hc (d : D) (n : ℤ) : ρ.hom ((ρ.hom d).coeff n) =
      AddMonoidAlgebra.single n ((ρ.hom d).coeff n) := by
    have h (z : D) : (coefficientMap i).hom (ρ.hom z) = (coaction a).hom (i.hom z) :=
      congrArg (fun f : D ⟶ laurentAlgebra B => f.hom z) he
    apply coefficientMap_injective i hi
    rw [h, coefficientMap_single, ← coefficientMap_coeff, h,
      coaction_coefficient_homogeneous]
  exact ⟨actionOfCoaction ρ h1 hc, fun t x => hact t x⟩

/-- A weight identity can be checked after inclusion of the coordinate algebra. -/
private theorem descend_weight (a : GmCoordinateAction.Action B) (b : GmCoordinateAction.Action D)
    (i : D ⟶ B) (hi : Function.Injective i.hom)
    (h : ∀ {C : CommAlgCat.{u} R} (t : Cˣ) (x : B ⟶ C), i ≫ a.act t x = b.act t (i ≫ x))
    (d : D) (n : ℕ)
    (hw : (coaction a).hom (i.hom d) = (universal B).val ^ n * (constant B).hom (i.hom d))
    (t : Cˣ) (x : D ⟶ C) : (b.act t x).hom d = t.val ^ n * x.hom d := by
  have hρ : coaction b ≫ coefficientMap i = i ≫ coaction a := by
    rw [← act_universal, coaction, h]
  have hd : (coaction b).hom d = (universal D).val ^ n * (constant D).hom d := by
    apply coefficientMap_injective i hi
    have hu := congrArg Units.val (map_coefficientMap_universal i)
    change (coefficientMap i).hom (universal D).val = _ at hu
    have hc : (coefficientMap i).hom ((constant D).hom d) = (constant B).hom (i.hom d) :=
      congrArg (fun f : D ⟶ laurentAlgebra B => f.hom d) (constant_coefficientMap i)
    rw [map_mul, map_pow, hu, hc, ← hw]
    exact congrArg (fun f : D ⟶ laurentAlgebra B => f.hom d) hρ
  have hu := congrArg Units.val (map_evaluate_universal x t)
  change (evaluate x t).hom (universal D).val = _ at hu
  have hc : (evaluate x t).hom ((constant D).hom d) = x.hom d :=
    congrArg (fun f : D ⟶ C => f.hom d) (constant_evaluate x t)
  rw [act_eq_coaction_evaluate, CommAlgCat.hom_comp, AlgHom.comp_apply, hd,
    map_mul, map_pow, hu, hc]

end Laurent

section Toral

variable (R X : Type u) [CommRing R] [AddCommGroup X]

private abbrev spaceRing := CommAlgCat.of (CommRingCat.of R) (toralAlgebra R X)

private def spaceUnits : GmCoordinateAction.Action (spaceRing R X) where
  act t x := CommAlgCat.ofHom (dilateToralPoint t.val x.hom)
  one {C} x := by
    apply CommAlgCat.hom_ext
    apply toralAlgHom_ext R
    intro χ
    simp
  mul {C} t s x := by
    apply CommAlgCat.hom_ext
    apply toralAlgHom_ext R
    intro χ
    simp [mul_assoc]
  naturality {C D} f t x := by
    apply CommAlgCat.hom_ext
    apply toralAlgHom_ext R
    intro χ
    simp

variable {X} {I : Type v} {Y : Type w} [AddCommGroup Y] (P : RootDatum I X Y)

private abbrev baseRing := CommAlgCat.of (CommRingCat.of R) (toralInvariants R P)

private abbrev inclusion : baseRing R P ⟶ spaceRing R X :=
  CommAlgCat.ofHom (toralInvariants R P).val

private theorem inclusion_injective : Function.Injective (inclusion R P).hom :=
  fun _ _ h => Subtype.ext h

private theorem invariant_coeff (d : baseRing R P) (n : ℤ) :
    ((coaction (spaceUnits R X)).hom ((inclusion R P).hom d)).coeff n ∈
      Set.range (inclusion R P).hom := by
  let B := spaceRing R X
  let a := spaceUnits R X
  let p := (coaction a).hom d.val
  refine ⟨⟨p.coeff n, fun w => ?_⟩, rfl⟩
  let f : B ⟶ B := CommAlgCat.ofHom (toralAction R P w)
  have hf : f ≫ coaction a = coaction a ≫ coefficientMap f := by
    rw [← act_universal, coaction]
    apply CommAlgCat.hom_ext
    exact (dilateToralPoint_action P (universal B).val (constant B).hom w).symm
  have he : (coefficientMap f).hom p = p := by
    have h := congrArg (fun g : B ⟶ laurentAlgebra B => g.hom d.val) hf.symm
    change (coefficientMap f).hom p = (coaction a).hom (toralAction R P w d.val) at h
    rw [d.property w] at h
    exact h
  change f.hom (p.coeff n) = p.coeff n
  rw [← coefficientMap_coeff, he]

end Toral

section Schemes

variable {R : CommRingCat.{u}} {B C D : CommAlgCat.{u} R}

private abbrev affine (B : CommAlgCat.{u} R) := (algSpec R).obj (op B)

private def points (B C : CommAlgCat.{u} R) : (B ⟶ C) ≃ (affine C ⟶ affine B) where
  toFun x := (algSpec R).map x.op
  invFun x := (algSpec.fullyFaithful.preimage x).unop
  left_inv := by intro x; simp
  right_inv := fun x => algSpec.fullyFaithful.map_preimage x

private theorem points_comp (x : B ⟶ C) (f : C ⟶ D) :
    points B D (x ≫ f) = points C D f ≫ points B C x :=
  (algSpec R).map_comp f.op x.op

private def units (C : CommAlgCat.{u} R) : (affine C ⟶ (Gm (Spec R)).X) ≃* Cˣ :=
  Gm.affinePointsEquiv ((algSpec R).obj (op C)).hom

private abbrev GmAction (B : CommAlgCat.{u} R) := SchemeAction (Gm (Spec R)).toGrp (affine B)

private def affineAct (a : GmCoordinateAction.Action B)
    (t : affine C ⟶ (Gm (Spec R)).X) (x : affine C ⟶ affine B) : affine C ⟶ affine B :=
  points B C (a.act (units C t) ((points B C).symm x))

private theorem affineAct_naturality (a : GmCoordinateAction.Action B)
    (f : C ⟶ D) (t : affine C ⟶ (Gm (Spec R)).X) (x : affine C ⟶ affine B) :
    affineAct a (points C D f ≫ t) (points C D f ≫ x) = points C D f ≫ affineAct a t x := by
  obtain ⟨y, rfl⟩ := (points B C).surjective x
  have h : units D (points C D f ≫ t) = Units.map f.hom.toRingHom.toMonoidHom (units C t) :=
    affinePointsEquiv_comp f t
  rw [affineAct, affineAct, h, ← points_comp, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, a.naturality, points_comp]

private theorem affineAct_one (a : GmCoordinateAction.Action B) (x : affine C ⟶ affine B) :
    affineAct a 1 x = x := by rw [affineAct, map_one, a.one, Equiv.apply_symm_apply]

private theorem affineAct_mul (a : GmCoordinateAction.Action B)
    (t s : affine C ⟶ (Gm (Spec R)).X) (x : affine C ⟶ affine B) :
    affineAct a (t * s) x = affineAct a t (affineAct a s x) := by
  simp only [affineAct, map_mul, a.mul, Equiv.symm_apply_apply]

private theorem affine_ext {X Y : Over (Spec R)} {f g : X ⟶ Y}
    (h : ∀ (A : CommAlgCat.{u} R) (x : affine A ⟶ X), x ≫ f = x ≫ g) : f = g :=
  over_hom_ext (R := R) (fun A _ _ x => h (CommAlgCat.of R A) x)

private theorem affine_glue {X Y : Over (Spec R)}
    (F : ∀ (A : CommAlgCat.{u} R), (affine A ⟶ X) → (affine A ⟶ Y))
    (hnat : ∀ (A E : CommAlgCat.{u} R) (f : A ⟶ E) (x : affine A ⟶ X),
      F E (points A E f ≫ x) = points A E f ≫ F A x) :
    ∃ g : X ⟶ Y, ∀ (A : CommAlgCat.{u} R) (x : affine A ⟶ X), x ≫ g = F A x := by
  obtain ⟨g, hg⟩ := exists_over_hom (R := R) (X := X) (Y := Y)
    (fun A _ _ => F (CommAlgCat.of R A))
    (fun A E _ _ _ _ φ x => hnat _ _ (CommAlgCat.ofHom φ) x)
  exact ⟨g, fun A x => hg A x⟩

/-- Realize an action on algebra points as an action over the base scheme. -/
private theorem realize (a : GmCoordinateAction.Action B) :
    ∃ s : GmAction B, ∀ {C : CommAlgCat.{u} R} (t : Cˣ) (x : B ⟶ C),
      s.act (unitPoint t) (points B C x) = points B C (a.act t x) := by
  let G := (Gm (Spec R)).X
  let X := affine B
  obtain ⟨f, hf⟩ := affine_glue (R := R) (X := G ⊗ X) (Y := X)
    (fun A y => affineAct a (y ≫ fst G X) (y ≫ snd G X))
    (fun A E φ y => by
      simp only [Category.assoc]
      exact affineAct_naturality a φ _ _)
  have hpt : ∀ {C : CommAlgCat.{u} R} (t : affine C ⟶ G) (x : affine C ⟶ X),
      lift t x ≫ f = affineAct a t x := by
    intro C t x
    have h := hf C (lift t x)
    rw [lift_fst, lift_snd] at h
    exact h
  refine ⟨schemeActionOfPointLaws (H := (Gm (Spec R)).toGrp) f
    (fun x => ?_) (fun t s x => ?_), ?_⟩
  · refine affine_ext fun A z => ?_
    rw [← Category.assoc, comp_lift, MonObj.comp_one, hpt, affineAct_one]
  · refine affine_ext fun A z => ?_
    simp only [← Category.assoc, comp_lift, MonObj.comp_mul, hpt, affineAct_mul]
  · intro C t x
    change lift ((units C).symm t) (points B C x) ≫ f = _
    rw [hpt, affineAct, MulEquiv.apply_symm_apply, Equiv.symm_apply_apply]

private theorem units_surjective (t : affine C ⟶ (Gm (Spec R)).X) :
    ∃ u : Cˣ, unitPoint (C := C) u = t :=
  ⟨units C t, (units C).symm_apply_apply t⟩

private theorem action_ext (s s' : GmAction B)
    (h : ∀ {C : CommAlgCat.{u} R} (t : Cˣ) (x : B ⟶ C),
      s.act (unitPoint t) (points B C x) = s'.act (unitPoint t) (points B C x)) : s = s' := by
  apply ModObj.ext
  change s.hom = s'.hom
  refine affine_ext fun C z => ?_
  have hz : lift (z ≫ fst _ _) (z ≫ snd _ _) = z := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  obtain ⟨t, ht⟩ := units_surjective (z ≫ fst _ _)
  obtain ⟨x, hx⟩ := (points B C).surjective (z ≫ snd _ _)
  simpa only [SchemeAction.act, ht, hx, hz] using h t x

private theorem equivariant_of_affine (s : GmAction B) (s' : GmAction D) (i : D ⟶ B)
    (h : ∀ {C : CommAlgCat.{u} R} (t : Cˣ) (x : B ⟶ C),
      s.act (unitPoint t) (points B C x) ≫ points D B i =
        s'.act (unitPoint t) (points D C (i ≫ x)))
    {T : Over (Spec R)} (t : T ⟶ (Gm (Spec R)).X) (x : T ⟶ affine B) :
    s.act t x ≫ points D B i = s'.act t (x ≫ points D B i) := by
  refine affine_ext fun C z => ?_
  rw [← Category.assoc, SchemeAction.naturality, SchemeAction.naturality, ← Category.assoc z x]
  obtain ⟨u, hu⟩ := units_surjective (z ≫ t)
  obtain ⟨y, hy⟩ := (points B C).surjective (z ≫ x)
  rw [← hu, ← hy, h, points_comp]

private theorem points_cancel (i : D ⟶ B) (hi : Function.Injective i.hom)
    {x y : affine D ⟶ affine C} (h : points D B i ≫ x = points D B i ≫ y) : x = y := by
  obtain ⟨x, rfl⟩ := (points C D).surjective x
  obtain ⟨y, rfl⟩ := (points C D).surjective y
  rw [← points_comp, ← points_comp] at h
  have e := (points C B).injective h
  apply congrArg
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro c
  exact hi (congrArg (fun f : C ⟶ B => f.hom c) e)

private theorem pull_act (s : GmAction B) (f : C ⟶ D) (t : Cˣ) (x : B ⟶ C) :
    points C D f ≫ s.act (unitPoint t) (points B C x) =
      s.act (unitPoint (Units.map f.hom.toRingHom.toMonoidHom t)) (points B D (x ≫ f)) := by
  rw [s.naturality, unitPoint_map, points_comp]
  rfl

/-- Agreement on toral lifts suffices because the Laurent extension of the
inclusion is injective and evaluation recovers all affine tests. -/
private theorem action_ext_along (s s' : GmAction D) (i : D ⟶ B) (hi : Function.Injective i.hom)
    (h : ∀ {C : CommAlgCat.{u} R} (t : Cˣ) (x : B ⟶ C),
      s.act (unitPoint t) (points D C (i ≫ x)) = s'.act (unitPoint t) (points D C (i ≫ x))) :
    s = s' := by
  have hu : s.act (unitPoint (universal D)) (points D _ (constant D)) =
      s'.act (unitPoint (universal D)) (points D _ (constant D)) := by
    apply points_cancel (coefficientMap i) (coefficientMap_injective i hi)
    rw [pull_act, pull_act, map_coefficientMap_universal, constant_coefficientMap, h]
  apply action_ext
  intro C t x
  have he := congrArg (fun g => points _ C (evaluate x t) ≫ g) hu
  rwa [pull_act, pull_act, map_evaluate_universal, constant_evaluate] at he

end Schemes

variable (R : Type u) [CommRing R] {X : Type u} [AddCommGroup X]
    {I : Type v} [Finite I] {Y : Type w} [AddCommGroup Y] (P : RootDatum I X Y)

private theorem existence : Nonempty (ToralDilation R P) := by
  obtain ⟨b, hb⟩ := restrictAction (spaceUnits R X) (inclusion R P)
    (inclusion_injective R P) (invariant_coeff R P)
  obtain ⟨s, hs⟩ := realize (spaceUnits R X)
  obtain ⟨s', hs'⟩ := realize b
  refine ⟨⟨s, s', ?_, ?_, ?_⟩⟩
  · intro A _ _ a x
    exact hs (C := CommAlgCat.of R A) a (CommAlgCat.ofHom x)
  · refine equivariant_of_affine s s' (inclusion R P) ?_
    intro C t x
    rw [hs, hs', ← points_comp, hb]
  · intro A _ _ a c
    let C := CommAlgCat.of (CommRingCat.of R) A
    let x : baseRing R P ⟶ C := CommAlgCat.ofHom c
    have he : (toralBasePoints R P A).symm (s'.act (unitPoint (C := C) a)
        (points (baseRing R P) C x)) = (b.act (C := C) a x).hom := by
      refine Eq.trans (congrArg (toralBasePoints R P A).symm (hs' (C := C) a x)) ?_
      exact (toralBasePoints R P A).symm_apply_apply (b.act (C := C) a x).hom
    refine (congrArg (fun f : toralInvariants R P →ₐ[R] A =>
      f (rootDiscriminant R P)) he).trans ?_
    refine descend_weight (C := C) (spaceUnits R X) b (inclusion R P) (inclusion_injective R P) hb
      (rootDiscriminant R P) (Nat.card I) ?_ a x
    exact dilateToralPoint_discriminant P (universal (spaceRing R X)).val
      (constant (spaceRing R X)).hom

private theorem uniqueness : Subsingleton (ToralDilation R P) := by
  constructor
  intro a b
  have hs : a.spaceAction = b.spaceAction := by
    apply action_ext (B := spaceRing R X)
    intro C t x
    exact (a.linear C t x.hom).trans (b.linear C t x.hom).symm
  have hb : a.baseAction = b.baseAction := by
    apply action_ext_along (D := baseRing R P) _ _ (inclusion R P) (inclusion_injective R P)
    intro C t x
    rw [points_comp]
    refine (a.equivariant (unitPoint t) (points _ C x)).symm.trans
      (Eq.trans ?_ (b.equivariant (unitPoint t) (points _ C x)))
    rw [hs]
  cases a
  cases b
  cases hs
  cases hb
  rfl

end ToralDilation

/-- The compatible homotheties exist and are unique over any base ring. -/
theorem toralDilation : ToralDilationStatement.{u,v,w} := by
  intro R X _ _ I _ Y _ P
  exact ⟨ToralDilation.existence R P, ToralDilation.uniqueness R P⟩

end Langlands.Ngo
