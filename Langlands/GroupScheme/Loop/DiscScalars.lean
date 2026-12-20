import Langlands.GroupScheme.AffineWeilTorusAdjunction
import Langlands.Algebra.Category.CommAlgCatExtendScalars
import Langlands.GroupScheme.Loop.ConjugatePicard
import Langlands.Ngo.Local.DiscCoverApproximation

/-! # Scalar changes for local Picard actions and their test discs -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
open CategoryTheory AlgebraicGeometry TensorProduct
open Langlands.Ngo.Local
universe u

namespace Langlands.GroupScheme.Loop

namespace Picard

variable {k K : CommRingCat.{u}} {P Q R : CommAlgCat.{u} k ⥤ CommGrpCat.{u+1}}
  {X Y Z : CommAlgCat.{u} k ⥤ Type (u+1)}
  {a : FunctorAction P X} {b : FunctorAction Q Y} {c : FunctorAction R Z}

/-- Pull an action back along a functor on test algebras. -/
def FunctorAction.whisker (a : FunctorAction P X) (F : CommAlgCat.{u} K ⥤ CommAlgCat.{u} k) :
    FunctorAction (F ⋙ P) (F ⋙ X) where
  action A := a.action (F.obj A)
  map_smul f j x := a.map_smul (F.map f) j x

/-- Whiskering preserves equivariant isomorphisms. -/
def ActionIso.whisker (e : ActionIso a b) (F : CommAlgCat.{u} K ⥤ CommAlgCat.{u} k) :
    ActionIso (a.whisker F) (b.whisker F) where
  group := Functor.isoWhiskerLeft F e.group
  space := Functor.isoWhiskerLeft F e.space
  equivariant A := e.equivariant (F.obj A)

/-- Changing isomorphic test algebras preserves the action. -/
def FunctorAction.whiskerIso (a : FunctorAction P X) {F H : CommAlgCat.{u} K ⥤ CommAlgCat.{u} k}
    (e : F ≅ H) : ActionIso (a.whisker F) (a.whisker H) where
  group := Functor.isoWhiskerRight e P
  space := Functor.isoWhiskerRight e X
  equivariant A := a.map_smul (e.hom.app A)

def ActionIso.trans (e : ActionIso a b) (d : ActionIso b c) : ActionIso a c where
  group := e.group ≪≫ d.group
  space := e.space ≪≫ d.space
  equivariant A p x := by
    change d.space.hom.app A (e.space.hom.app A _) = _
    rw [e.equivariant, d.equivariant]
    rfl

def ActionIso.symm (e : ActionIso a b) : ActionIso b a where
  group := e.group.symm
  space := e.space.symm
  equivariant A p x := by
    change e.space.inv.app A _ = (a.action A).smul (e.group.inv.app A p) (e.space.inv.app A x)
    apply (e.space.app A).toEquiv.injective
    change e.space.hom.app A (e.space.inv.app A _) = e.space.hom.app A _
    rw [e.equivariant]
    simp

end Picard

namespace DiscScalars

/-- Map of power series discs induced by coefficient extension. -/
def coeff (k K : Type u) [CommRing k] [CommRing K] [Algebra k K] :
    Spec (CommRingCat.of (PowerSeries K)) ⟶ Spec (CommRingCat.of (PowerSeries k)) :=
  Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap k K)))

variable (k kv k' : Type u) [Field k] [Field kv] [Field k'] [Algebra k kv] [Algebra k k']

/-- Extend the coefficients in a series and send the second tensor factor to constants. -/
def series : DiscExtension k kv k' →ₐ[k] PowerSeries (kv ⊗[k] k') :=
  Algebra.TensorProduct.lift (PowerSeries.mapAlgHom Algebra.TensorProduct.includeLeft)
    ((IsScalarTower.toAlgHom k (kv ⊗[k] k') (PowerSeries (kv ⊗[k] k'))).comp
      Algebra.TensorProduct.includeRight) (fun _ _ => Commute.all _ _)

theorem series_left (x : PowerSeries kv) :
    series k kv k' (algebraMap (PowerSeries kv) (DiscExtension k kv k') x) =
      PowerSeries.map (algebraMap kv (kv ⊗[k] k')) x := by
  change series k kv k' (x ⊗ₜ[k] 1) = _
  rw [series, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

/-- The power series disc over the tensor product maps to the extended disc. -/
def probe : Over.mk (coeff kv (kv ⊗[k] k')) ⟶ Over.mk (discExtensionMap k kv k') :=
  Over.homMk (Spec.map (CommRingCat.ofHom (series k kv k').toRingHom)) (by
    change _ ≫ discExtensionMap k kv k' = coeff kv (kv ⊗[k] k')
    unfold discExtensionMap coeff
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact series_left k kv k' x)

/-- The tests for Weil restriction to `k`, followed on functors by extension to `k'`. -/
abbrev oldTests : CommAlgCat.{u} (CommRingCat.of k') ⥤ CommAlgCat.{u} (CommRingCat.of kv) :=
  AffineWeil.restrictScalars k k' ⋙ Langlands.CommAlgCat.extendScalars (CommRingCat.of k) kv

private def constants (A : CommAlgCat.{u} (CommRingCat.of k')) :
    k' →ₐ[k] (AffineWeil.restrictScalars k k').obj A where
  __ := algebraMap k' A
  commutes' _ := rfl

private def tensorMap (A : CommAlgCat.{u} (CommRingCat.of k')) :
    (kv ⊗[k] k') →ₐ[kv] (oldTests k kv k').obj A :=
  Algebra.TensorProduct.map (AlgHom.id kv kv) (constants k k' A)

private def test (A : CommAlgCat.{u} (CommRingCat.of k')) :
    CommAlgCat.{u} (CommRingCat.of (kv ⊗[k] k')) :=
  letI := (tensorMap k kv k' A).toRingHom.toAlgebra
  CommAlgCat.of (CommRingCat.of (kv ⊗[k] k')) ((oldTests k kv k').obj A)

private theorem tensorMap_natural {A B : CommAlgCat.{u} (CommRingCat.of k')} (f : A ⟶ B) :
    ((oldTests k kv k').map f).hom.comp (tensorMap k kv k' A) = tensorMap k kv k' B := by
  apply AlgHom.ext
  intro u
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul x a =>
    exact congrArg (fun y : (AffineWeil.restrictScalars k k').obj B => x ⊗ₜ[k] y)
      (f.hom.commutes a)

/-- Evaluate the extended action on `kv ⊗[k] R` with its algebra structure over
`kv ⊗[k] k'`, for a `k'`-algebra `R`. -/
def tests : CommAlgCat.{u} (CommRingCat.of k') ⥤ CommAlgCat.{u} (CommRingCat.of (kv ⊗[k] k')) where
  obj := test k kv k'
  map {A B} f := ConcreteCategory.ofHom {
    __ := ((oldTests k kv k').map f).hom.toRingHom
    commutes' := fun x => DFunLike.congr_fun (tensorMap_natural k kv k' f) x }
  map_id A := by
    apply CommAlgCat.hom_ext
    ext x
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ((oldTests k kv k').map_id A)) x
  map_comp f g := by
    apply CommAlgCat.hom_ext
    ext x
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ((oldTests k kv k').map_comp f g)) x

/-- Forgetting the extended coefficients in the tests recovers the base-changed
Weil restriction tests by the identity on the tensor product. -/
def testsIso : tests k kv k' ⋙ AffineWeil.restrictScalars kv (kv ⊗[k] k') ≅ oldTests k kv k' :=
  NatIso.ofComponents (fun A => {
    hom := ConcreteCategory.ofHom {
      __ := RingHom.id ((oldTests k kv k').obj A)
      commutes' := fun x => (tensorMap k kv k' A).commutes x }
    inv := ConcreteCategory.ofHom {
      __ := RingHom.id ((oldTests k kv k').obj A)
      commutes' := fun x => ((tensorMap k kv k' A).commutes x).symm }
    hom_inv_id := by apply CommAlgCat.hom_ext; ext x; rfl
    inv_hom_id := by apply CommAlgCat.hom_ext; ext x; rfl }) (by
    intro A B f
    apply CommAlgCat.hom_ext
    ext x
    rfl)

end DiscScalars
end Langlands.GroupScheme.Loop
