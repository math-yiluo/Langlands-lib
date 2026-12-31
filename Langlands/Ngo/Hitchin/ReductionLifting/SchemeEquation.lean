import Langlands.Ngo.Hitchin.ReductionLifting.AffineEquation
import Langlands.Ngo.Hitchin.ReductionLifting.Combinations

/-! # Descent of equations between lifts of maps of schemes -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.SmoothLifting

namespace Langlands.Ngo.Hitchin.ReductionLifting.Test

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {S : Scheme.{u}} {U V U' V' : Test S} {X Y : Over S}

private lemma lift_iff {A : CommRingCat.{u}} {I J : Ideal A} (hIJ : I = J)
    {x₀ : Spec (CommRingCat.of (A ⧸ I)) ⟶ X.left}
    {x₁ : Spec (CommRingCat.of (A ⧸ J)) ⟶ X.left} {s t : Spec A ⟶ S}
    (e : GLift X.hom I x₀ s) (e' : GLift X.hom J x₁ t) (he : e.1 = e'.1)
    (y : Spec A ⟶ X.left) : IsGlobalLift X.hom I x₀ s y ↔ IsGlobalLift X.hom J x₁ t y := by
  subst J
  have hx : x₀ = x₁ := e.2.1.symm.trans ((congrArg (_ ≫ ·) he).trans e'.2.1)
  have hs : s = t := e.2.2.symm.trans ((congrArg (· ≫ _) he).trans e'.2.2)
  rw [hx, hs]

/-- A projection given by extension of the ring and the square-zero ideal. -/
structure Change [Algebra U.A U'.A] (p : U'.obj ⟶ U.obj) : Prop where
  map : Spec.map (CommRingCat.ofHom (algebraMap U.A U'.A)) = p.left
  ideal : U.I.map (algebraMap U.A U'.A) = U'.I

private lemma change_equiv {A D M N P : Type*} [CommRing A] [CommRing D] [Algebra A D]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module A M] [Module A N] [Module D N]
    [Module A P] [Module D P] [IsScalarTower A D N] [IsScalarTower A D P]
    {f : M →ₗ[A] N} (h : IsBaseChange D f) (E : N ≃ₗ[D] P) :
    ∃ t : M →ₗ[A] P, IsBaseChange D t ∧ ∀ x, t x = E (f x) := by
  refine ⟨(E.toLinearMap.restrictScalars A).comp f, ?_, fun x => rfl⟩
  refine IsBaseChange.of_equiv (h.equiv.trans E) fun x => ?_
  rw [LinearEquiv.trans_apply, h.equiv_tmul, one_smul]
  rfl

lemma Change.module [Algebra U.A U'.A] [Module.Flat U.A U'.A] [Smooth X.hom]
    {p : U'.obj ⟶ U.obj} (h : Change (U := U) (U' := U') p) (e : U.obj ⟶ X)
    [Module U.A (U'.M (p ≫ e))] [IsScalarTower U.A U'.A (U'.M (p ≫ e))] :
    ∃ t : U.M e →ₗ[U.A] U'.M (p ≫ e), IsBaseChange U'.A t ∧
      ∀ x, U'.point (t x) = p ≫ U.point x := by
  have he : (GLift.res U'.A (U.origin e)).1 = (U'.origin (p ≫ e)).1 := congrArg (· ≫ e.left) h.map
  let E := LiftModule.equivOfIff (U.sq.map (algebraMap U.A U'.A)) U'.sq
    (GLift.res U'.A (U.origin e)) (U'.origin (p ≫ e))
    (lift_iff (X := X) h.ideal _ _ he) he
  let iD := LiftModule.instModuleOf (T := U'.A) (U.sq.map (algebraMap U.A U'.A))
    (GLift.res U'.A (U.origin e))
  let iA := LiftModule.instModuleBc (C := U.A) (I := U.I) (x₀ := U.red ≫ e.left)
    (s := U.s) U'.A (hI' := U.sq.map (algebraMap U.A U'.A)) (e' := GLift.res U'.A (U.origin e))
  let iAD := LiftModule.isScalarTower_bc (C := U.A) (I := U.I) (x₀ := U.red ≫ e.left)
    (s := U.s) U'.A (hI' := U.sq.map (algebraMap U.A U'.A)) (e' := GLift.res U'.A (U.origin e))
  have hc := LiftModule.isBaseChange_resLin U.sq (U.origin e) U'.A
  obtain ⟨t, ht, ht'⟩ := @change_equiv U.A U'.A (U.M e) _ (U'.M (p ≫ e))
    _ _ _ _ _ _ _ iA iD inferInstance inferInstance iAD inferInstance _ hc E
  refine ⟨t, ht, fun x => ?_⟩
  rw [ht']
  exact Over.OverMorphism.ext (congrArg (· ≫ (U.point x).left) h.map)

variable (R : Type u) [CommRing R] [Algebra R U.A] [Algebra R V.A]

/-- Preservation of affine combinations with coefficients in a common base ring. -/
def Preserves (F : (U.obj ⟶ X) → (V.obj ⟶ Y)) : Prop :=
  ∀ ⦃a b : R⦄ ⦃e x y z⦄, U.Comb (algebraMap R U.A a) (algebraMap R U.A b) e x y z →
    V.Comb (algebraMap R V.A a) (algebraMap R V.A b) (F e) (F x) (F y) (F z)

variable {R} {F G : (U.obj ⟶ X) → (V.obj ⟶ Y)}

namespace Preserves

variable (hF : Preserves (U := U) (V := V) R F) {e : U.obj ⟶ X} {w : V.obj ⟶ Y}

include hF in
lemma same (h : V.Same (F e) w) (x : U.M e) : V.Same (F (U.point x)) w := by
  have hh := hF (U.point_comb 0 x x (algebraMap R U.A 0) (algebraMap R U.A 0))
  exact Eq.trans hh.hx h

/-- Values in coordinates at a specified origin in the target. -/
def eval (h : V.Same (F e) w) (x : U.M e) : V.M w :=
  V.pack w (F (U.point x)) (hF.same h x)

lemma affine (h : V.Same (F e) w) (x y : U.M e) (a b : R) :
    hF.eval h (algebraMap R U.A a • x + algebraMap R U.A b • y) =
      hF.eval h 0 + (algebraMap R V.A a • (hF.eval h x - hF.eval h 0) +
        algebraMap R V.A b • (hF.eval h y - hF.eval h 0)) := by
  apply V.point_injective w
  have hc := U.point_comb 0 x y (algebraMap R U.A a) (algebraMap R U.A b)
  rw [sub_zero, sub_zero, zero_add] at hc
  exact (hF hc).unique (V.point_comb (hF.eval h 0) (hF.eval h x) (hF.eval h y) _ _)

end Preserves


section Pushout

variable (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
  [Algebra R U.A] [Algebra R U'.A] [Algebra B U'.A] [Algebra U.A U'.A]
  [IsScalarTower R U.A U'.A] [IsScalarTower R B U'.A] [Algebra.IsPushout R B U.A U'.A]
  [Module.Flat U.A U'.A] [Smooth X.hom]

lemma Change.baseChange {p : U'.obj ⟶ U.obj} (h : Change (U := U) (U' := U') p)
    (e : U.obj ⟶ X) [Module R (U.M e)] [IsScalarTower R U.A (U.M e)]
    [Module R (U'.M (p ≫ e))] [IsScalarTower R U'.A (U'.M (p ≫ e))]
    [Module B (U'.M (p ≫ e))] [IsScalarTower B U'.A (U'.M (p ≫ e))]
    [IsScalarTower R B (U'.M (p ≫ e))] :
    ∃ t : U.M e →ₗ[R] U'.M (p ≫ e), IsBaseChange B t ∧
      ∀ x, U'.point (t x) = p ≫ U.point x := by
  let : Module U.A (U'.M (p ≫ e)) := Module.compHom _ (algebraMap U.A U'.A)
  let : IsScalarTower U.A U'.A (U'.M (p ≫ e)) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : IsScalarTower R U.A (U'.M (p ≫ e)) := IsScalarTower.of_algebraMap_smul fun a x => by
    change algebraMap U.A U'.A (algebraMap R U.A a) • x = a • x
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_smul]
  obtain ⟨t, ht, hte⟩ := h.module e
  exact ⟨t.restrictScalars R, baseChange_pushout ht, hte⟩

end Pushout

namespace Preserves

variable (hF : Preserves (U := U) (V := V) R F) (hG : Preserves (U := U) (V := V) R G)
  {e : U.obj ⟶ X} {w : V.obj ⟶ Y} (hf : V.Same (F e) w) (hg : V.Same (G e) w)

def diff (x : U.M e) : V.M w := hF.eval hf x - hG.eval hg x

lemma diff_zero (x : U.M e) : hF.diff hG hf hg x = 0 ↔ F (U.point x) = G (U.point x) := by
  rw [diff, sub_eq_zero, ← (V.point_injective w).eq_iff]
  rfl

lemma diff_affine [Module R (U.M e)] [IsScalarTower R U.A (U.M e)]
    [Module R (V.M w)] [IsScalarTower R V.A (V.M w)] (x y : U.M e) (a b : R) :
    hF.diff hG hf hg (a • x + b • y) = hF.diff hG hf hg 0 +
      (a • (hF.diff hG hf hg x - hF.diff hG hf hg 0) +
        b • (hF.diff hG hf hg y - hF.diff hG hf hg 0)) := by
  have h₁ := hF.affine hf x y a b
  have h₂ := hG.affine hg x y a b
  simp only [IsScalarTower.algebraMap_smul] at h₁ h₂
  unfold diff
  rw [h₁, h₂]
  simp only [smul_sub]
  abel

end Preserves


section Solve

variable {B : Type u} [CommRing B] [Algebra R B] [Module.FaithfullyFlat R B]
  [Algebra R U'.A] [Algebra B U'.A] [Algebra U.A U'.A]
  [IsScalarTower R U.A U'.A] [IsScalarTower R B U'.A] [Algebra.IsPushout R B U.A U'.A]
  [Algebra R V'.A] [Algebra B V'.A] [Algebra V.A V'.A]
  [IsScalarTower R V.A V'.A] [IsScalarTower R B V'.A] [Algebra.IsPushout R B V.A V'.A]
  [Module.Flat U.A U'.A] [Module.Flat V.A V'.A] [Smooth X.hom] [Smooth Y.hom]

/-- For two operations on maps into smooth schemes, assume preservation of affine
combinations, compatibility with a faithfully flat extension, and equality at a
chosen map after reduction. If a solution lifting that reduction exists after
extension, a solution lifting it exists before extension. -/
theorem solve {p : U'.obj ⟶ U.obj} {q : V'.obj ⟶ V.obj}
    (hp : Change (U := U) (U' := U') p) (hq : Change (U := V) (U' := V') q)
    {F' G' : (U'.obj ⟶ X) → (V'.obj ⟶ Y)}
    (hF : Preserves (U := U) (V := V) R F) (hG : Preserves (U := U) (V := V) R G)
    (hF' : Preserves (U := U') (V := V') B F') (hG' : Preserves (U := U') (V := V') B G')
    (hf : ∀ x, F' (p ≫ x) = q ≫ F x) (hg : ∀ x, G' (p ≫ x) = q ≫ G x)
    (e : U.obj ⟶ X) (he : V.Same (F e) (G e)) (x' : U'.obj ⟶ X)
    (hx' : U'.Same x' (p ≫ e)) (hs : F' x' = G' x') :
    ∃ x, U.Same x e ∧ F x = G x := by
  let : Module R (U.M e) := Module.compHom _ (algebraMap R U.A)
  let : Module R (V.M (G e)) := Module.compHom _ (algebraMap R V.A)
  let : Module R (U'.M (p ≫ e)) := Module.compHom _ (algebraMap R U'.A)
  let : Module R (V'.M (q ≫ G e)) := Module.compHom _ (algebraMap R V'.A)
  let : Module B (U'.M (p ≫ e)) := Module.compHom _ (algebraMap B U'.A)
  let : Module B (V'.M (q ≫ G e)) := Module.compHom _ (algebraMap B V'.A)
  let : IsScalarTower R U.A (U.M e) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : IsScalarTower R V.A (V.M (G e)) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : IsScalarTower R U'.A (U'.M (p ≫ e)) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : IsScalarTower R V'.A (V'.M (q ≫ G e)) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : IsScalarTower B U'.A (U'.M (p ≫ e)) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : IsScalarTower B V'.A (V'.M (q ≫ G e)) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : IsScalarTower R B (U'.M (p ≫ e)) := IsScalarTower.of_algebraMap_smul fun a x => by
    change algebraMap B U'.A (algebraMap R B a) • x = algebraMap R U'.A a • x
    rw [← IsScalarTower.algebraMap_apply]
  let : IsScalarTower R B (V'.M (q ≫ G e)) := IsScalarTower.of_algebraMap_smul fun a x => by
    change algebraMap B V'.A (algebraMap R B a) • x = algebraMap R V'.A a • x
    rw [← IsScalarTower.algebraMap_apply]
  obtain ⟨t, ht, htp⟩ := hp.baseChange R B e
  obtain ⟨v, hv, hvq⟩ := hq.baseChange R B (G e)
  have he' : V'.Same (F' (p ≫ e)) (q ≫ G e) := by
    have H := V'.same_point (v (V.pack (G e) (F e) he))
    rw [hvq] at H
    rw [hf]
    exact H
  have hg' : V'.Same (G' (p ≫ e)) (q ≫ G e) := by rw [hg]; rfl
  have comm : ∀ x, hF'.diff hG' he' hg' (t x) = v (hF.diff hG he rfl x) := by
    intro x
    rw [Preserves.diff, Preserves.diff, map_sub]
    congr 1
    · apply V'.point_injective (q ≫ G e)
      rw [hvq]
      change F' (U'.point (t x)) = q ≫ F (U.point x)
      rw [htp, hf]
    · apply V'.point_injective (q ≫ G e)
      rw [hvq]
      change G' (U'.point (t x)) = q ≫ G (U.point x)
      rw [htp, hg]
  let z' : U'.M (p ≫ e) := U'.pack _ _ hx'
  obtain ⟨x, hx⟩ := solve_affine ht hv _ _ (hF.diff_affine hG he rfl)
    (hF'.diff_affine hG' he' hg') comm z' ((hF'.diff_zero hG' he' hg' z').mpr hs)
  exact ⟨U.point x, U.same_point x, (hF.diff_zero hG he rfl x).mp hx⟩

end Solve

end Langlands.Ngo.Hitchin.ReductionLifting.Test
