import Langlands.Ngo.CameralFlatTest
import Langlands.Ngo.CameralWallDescent

/-! # Testing the cameral inverse on flat algebras above root hyperplanes -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped TensorProduct
universe u v

namespace Langlands.Ngo.Cameral.Wall
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] {ι : Type v} [Finite ι] {X Y : Type u}
    [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
    {J : GroupScheme (Spec (CommRingCat.of (toralInvariants k P)))}

local notation "R" => toralInvariants k P
local notation "D" => rootDiscriminant k P
local notation "S" => toralAlgebra k X
local notation "obj" => CommAlgCat.of (CommRingCat.of R)

/-- Extension after passage to any algebra over a given test ring `C`,
for any injective map that makes the discriminant invertible. -/
def LocalLift (j : J.affinePointFunctor ⟶ fixed k P) (C : Type u) [CommRing C] [Algebra R C] : Prop :=
  ∀ (B U : Type u) [CommRing B] [CommRing U] [Algebra R B] [Algebra R U],
    (C →ₐ[R] B) → ∀ f : B →ₐ[R] U, Function.Injective f → IsUnit (algebraMap R U D) →
    ∀ a : fixedPoints k P (obj B), a ∈ rootPoints k P (obj B) →
    ∀ x : Lie.AffinePoints J U, j.app (obj U) x = (fixed k P).map (CommAlgCat.ofHom f) a →
    ∃ y : Lie.AffinePoints J B, Lie.affineMap J f y = x

section BaseChange
variable {A T B U C : Type u} [CommRing A] [CommRing T] [CommRing B] [CommRing U] [CommRing C]
    [Algebra (toralInvariants k P) A] [Algebra (toralInvariants k P) T]
    [Algebra (toralInvariants k P) B] [Algebra (toralInvariants k P) U]
    [Algebra (toralInvariants k P) C]

omit [Finite ι] in
private theorem square {A B T U : Test k P} {j : J.affinePointFunctor ⟶ fixed k P}
    (f : A ⟶ T) (b : A ⟶ B) (t : T ⟶ U) (i : B ⟶ U) (he : f ≫ t = b ≫ i)
    {a : fixedPoints k P A} {x : J.affinePoints T} (hx : j.app T x = (fixed k P).map f a) :
    j.app U (J.affinePointMap t x) = (fixed k P).map i ((fixed k P).map b a) := by
  have hn := ConcreteCategory.congr_hom (j.naturality t) x
  change j.app U (J.affinePointMap t x) = (fixed k P).map t (j.app T x) at hn
  rw [hn, hx]
  change ((fixed k P).map f ≫ (fixed k P).map t) a = ((fixed k P).map b ≫ (fixed k P).map i) a
  rw [← Functor.map_comp, ← Functor.map_comp, he]

private theorem base_change {j : J.affinePointFunctor ⟶ fixed k P} (h : LocalLift j C)
    (g : C →ₐ[R] B) (f : A →ₐ[R] T) (b : A →ₐ[R] B) (t : T →ₐ[R] U) (i : B →ₐ[R] U)
    (hi : Function.Injective i) (hu : IsUnit (algebraMap R T D)) (he : t.comp f = i.comp b)
    {a : fixedPoints k P (obj A)} (ha : a ∈ rootPoints k P (obj A))
    {x : Lie.AffinePoints J T} (hx : j.app (obj T) x = (fixed k P).map (CommAlgCat.ofHom f) a) :
    ∃ y : Lie.AffinePoints J B, Lie.affineMap J i y = Lie.affineMap J t x := by
  have hu' := hu.map t
  rw [AlgHom.commutes] at hu'
  have ha' : (fixed k P).map (CommAlgCat.ofHom b) a ∈ rootPoints k P (obj B) :=
    (rootMap (P := P) (k := k) (CommAlgCat.ofHom b) ⟨a, ha⟩).property
  apply h B U g i hi hu' _ ha'
  exact square (j := j) (CommAlgCat.ofHom f) (CommAlgCat.ofHom b) (CommAlgCat.ofHom t)
    (CommAlgCat.ofHom i) (congrArg CommAlgCat.ofHom he) (a := a) (x := x) hx

private theorem local_dvd [IsAffineHom J.X.hom] [Module.Flat R C]
    {j : J.affinePointFunctor ⟶ fixed k P} (h : LocalLift j C)
    (f : A →ₐ[R] T) (hf : Function.Injective f) (hu : IsUnit (algebraMap R T D))
    {a : fixedPoints k P (obj A)} (ha : a ∈ rootPoints k P (obj A))
    {x : Lie.AffinePoints J T} (hx : j.app (obj T) x = (fixed k P).map (CommAlgCat.ofHom f) a)
    (c : Lie.coordinateAlgebra J) (d : R) (r : A)
    (hr : Lie.pointCoordinates J x c * f (algebraMap R A d) = f r) :
    algebraMap R (C ⊗[R] A) d ∣ (1 : C) ⊗ₜ[R] r := by
  let b : A →ₐ[R] C ⊗[R] A := Algebra.TensorProduct.includeRight
  let t : T →ₐ[R] C ⊗[R] T := Algebra.TensorProduct.includeRight
  let i := Algebra.TensorProduct.map (AlgHom.id R C) f
  have hi : Function.Injective i :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := C) f.toLinearMap hf
  have he : t.comp f = i.comp b := by
    ext a
    change (1 : C) ⊗ₜ[R] f a = i (1 ⊗ₜ[R] a)
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  obtain ⟨y, hy⟩ := base_change (j := j) h Algebra.TensorProduct.includeLeft f b t i hi hu he (a := a) ha (x := x) hx
  have hd := numerator (G := J) (x := x) (y := y) f b t i hi (DFunLike.congr_fun he) hy c _ _ hr
  rw [AlgHom.commutes] at hd
  exact hd

end BaseChange

variable {H : GroupScheme (Spec (CommRingCat.of (toralInvariants k P)))}
    [IsAffineHom J.X.hom] [IsAffineHom H.X.hom] [Flat J.X.hom] [Flat H.X.hom]
    [Module.Flat (toralInvariants k P) (toralAlgebra k X)] [IsDomain (toralAlgebra k X)]

/-- A flat test above each root hyperplane suffices. The test has to
detect divisibility by its root, and the inverse must extend over its
algebras in the sense of `LocalLift`. -/
theorem factor_iso_of_walls (e : H.affinePointFunctor ≅ rootFunctor k P)
    (j : J.affinePointFunctor ⟶ fixed k P) (hj : IsRegularIso P j)
    (hm : ∀ A a, j.app A a ∈ rootPoints k P A)
    (hn : ∀ i, toralLinear k (P.root i) ≠ 0)
    (C : ι → Type u) [∀ i, CommRing (C i)] [∀ i, Algebra S (C i)] [∀ i, Module.Flat S (C i)]
    (detect : ∀ i (s : S), algebraMap S (C i) (toralLinear k (P.root i)) ∣ algebraMap S (C i) s →
      toralLinear k (P.root i) ∣ s)
    (hl : ∀ i, letI := Algebra.compHom (C i) (algebraMap R S)
               LocalLift j (C i)) :
    IsIso (factor j hm) := by
  have hd : D ≠ 0 := by
    let := Fintype.ofFinite ι
    intro h
    have h' : (D).val = 0 := congrArg Subtype.val h
    rw [rootDiscriminant_val] at h'
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => hn i) h'
  let : ∀ i, Algebra R (C i) := fun i => Algebra.compHom (C i) (algebraMap R S)
  have : ∀ i, IsScalarTower R S (C i) :=
    fun i => IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : ∀ i, Module.Flat R (C i) := fun i => Module.Flat.trans R S (C i)
  apply factor_iso_of_extension e j hj hm hd
  intro A hA T _ _ _ _ _ a ha x hx
  have hf := away_injective (A := A) D hd T
  have hu : IsUnit (algebraMap R T D) := by
    rw [IsScalarTower.algebraMap_apply R A T]
    exact IsLocalization.Away.algebraMap_isUnit _
  refine lift_away (G := J) (algebraMap R A D) hf x ?_
  intro c n r hr
  rw [← map_pow] at hr ⊢
  apply flat_dvd (D ^ n) C
  · exact discriminant_dvd P hn C detect n
  · intro i
    exact local_dvd (j := j) (C := C i) (hl i) (IsScalarTower.toAlgHom R A T) hf hu
      (a := a) ha (x := x) hx c (D ^ n) r hr

end Langlands.Ngo.Cameral.Wall
