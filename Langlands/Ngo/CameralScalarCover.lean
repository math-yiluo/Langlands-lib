import Langlands.Ngo.CameralTransfer
import Langlands.Ngo.Local.DiscArc
import Langlands.Ngo.ToralCoverFreeProof

/-! # Change of ground field on cameral covers of affine tests -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped TensorProduct
universe u v w z

namespace Langlands.Ngo.Cameral

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {I : Type v} {J : Type w} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}

/-- Evaluate the test functor after giving the parameter by a ring map. -/
abbrev parameterTest {R : Type u} [CommRing R] (a : toralInvariants k P →+* R) :
    CommAlgCat.{u} (CommRingCat.of R) ⥤ Test k P :=
  letI := a.toAlgebra
  AffineWeil.restrictScalars (toralInvariants k P) R

/-- On a test over the extended field, restrict invariant polynomials to the old field. -/
abbrev scalarTest (k K : Type u) [Field k] [Field K] [Algebra k K] (P : RootDatum I X Y) :
    Test K P ⥤ Test k P :=
  parameterTest (invariantScalarMap k K P)

section Coefficients

variable {R R' B B' S : Type u} [CommRing R] [CommRing R'] [CommRing B] [CommRing B']
  [CommRing S] [Algebra R B] [Algebra R' B'] [Algebra R S] [Algebra R' S]
  (i : R →+* R') (j : B →+* B')
  (hS : ∀ r, algebraMap R' S (i r) = algebraMap R S r)
  (hB : ∀ r, j (algebraMap R B r) = algebraMap R' B' (i r))

private def onCoefficients : S ⊗[R] B →ₐ[S] S ⊗[R'] B' := by
  refine AlgHom.liftEquiv R S _ _ ⟨Algebra.TensorProduct.includeRight.toRingHom.comp j, ?_⟩
  intro r
  change (1 : S) ⊗ₜ[R'] j (algebraMap R B r) = algebraMap R S r ⊗ₜ[R'] (1 : B')
  rw [hB, ← hS, ← Algebra.TensorProduct.algebraMap_apply']
  rfl

private theorem onCoefficients_tmul (s : S) (b : B) :
    onCoefficients i j hS hB (s ⊗ₜ[R] b) = s ⊗ₜ[R'] j b := by
  change s • ((1 : S) ⊗ₜ[R'] j b) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem bijective_of_spanning {n : ℕ}
    (b : Module.Basis (Fin n) R B) (c : Module.Basis (Fin n) R' B')
    (hs : ∀ y : B', ∀ s : S, ∃ x, onCoefficients i j hS hB x = s ⊗ₜ[R'] y) :
    Function.Bijective (onCoefficients i j hS hB) := by
  let e := (b.baseChange S).equiv (c.baseChange S) (Equiv.refl _)
  have : Module.Finite S (S ⊗[R'] B') := Module.Finite.of_basis (c.baseChange S)
  apply OrzechProperty.bijective_of_surjective_of_injective e.toLinearMap
    (onCoefficients i j hS hB).toLinearMap e.injective
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul s y => exact hs y s
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ u v⟩

end Coefficients

private theorem agree_add {B C : Type u} [CommRing B] [CommRing C] (f g : B →+* C)
    (x y : B) (hx : f x = g x) (hy : f y = g y) : f (x + y) = g (x + y) := by
  rw [map_add, map_add, hx, hy]

variable (k) (A : Test K P)

/-- Extend only the toral coordinate in the cover algebra of the test. -/
def scalarCover :
    coverRing k P ((scalarTest k K P).obj A) →+* coverRing K P A := by
  letI : Algebra (toralInvariants k P) A := Algebra.compHom A (invariantScalarMap k K P)
  exact (Algebra.TensorProduct.comm (toralInvariants K P) A (toralAlgebra K X)).toRingEquiv.toRingHom.comp
    ((onCoefficients (S := A) (invariantScalarMap k K P) (toralScalarMap k K X)
      (fun _ => rfl) (fun _ => rfl)).toRingHom.comp
      (Algebra.TensorProduct.comm (toralInvariants k P) (toralAlgebra k X) A).toRingEquiv.toRingHom)

theorem scalarCover_tmul (b : toralAlgebra k X) (s : (scalarTest k K P).obj A) :
    scalarCover k A (b ⊗ₜ[toralInvariants k P] s) =
      toralScalarMap k K X b ⊗ₜ[toralInvariants K P] (show A from s) := by
  let : Algebra (toralInvariants k P) A := Algebra.compHom A (invariantScalarMap k K P)
  exact congrArg (Algebra.TensorProduct.comm (toralInvariants K P) A (toralAlgebra K X))
    (onCoefficients_tmul (S := A) (invariantScalarMap k K P) (toralScalarMap k K X)
      (fun _ => rfl) (fun _ => rfl) s b)

theorem scalarCover_act (w : P.weylGroup) (t : coverRing k P ((scalarTest k K P).obj A)) :
    scalarCover k A (FixedWeil.act (toralInvariantAction k P) _ w t) =
      FixedWeil.act (toralInvariantAction K P) A w (scalarCover k A t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact agree_add ((scalarCover k A).comp
      (FixedWeil.act (toralInvariantAction k P) _ w).toRingHom)
      ((FixedWeil.act (toralInvariantAction K P) A w).toRingHom.comp (scalarCover k A)) x y hx hy
  | tmul b s =>
    rw [scalarCover_tmul]
    change scalarCover k A (toralAction k P w b ⊗ₜ[toralInvariants k P] s) =
      toralAction K P w (toralScalarMap k K X b) ⊗ₜ[toralInvariants K P] (show A from s)
    rw [scalarCover_tmul, toralScalarMap_action]

theorem scalarCover_natural {A C : Test K P} (g : A ⟶ C)
    (t : coverRing k P ((scalarTest k K P).obj A)) :
    scalarCover k C (coverMap ((scalarTest k K P).map g) t) = coverMap g (scalarCover k A t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact agree_add ((scalarCover k C).comp (coverMap ((scalarTest k K P).map g)))
      ((coverMap g).comp (scalarCover k A)) x y hx hy
  | tmul b s =>
    rw [scalarCover_tmul]
    exact scalarCover_tmul k C b (((scalarTest k K P).map g).hom s)

theorem scalarCover_transfer {G : RootDatum J X Y} (h : IsRootSubdatum G P)
    (t : coverRing k G ((scalarTest k K G).obj ((transferTest K h).obj A))) :
    scalarCover k A (transferRing h ((scalarTest k K P).obj A) t) =
      transferRing h A (scalarCover k ((transferTest K h).obj A) t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact agree_add ((scalarCover k A).comp (transferRing h ((scalarTest k K P).obj A)))
      ((transferRing h A).comp (scalarCover k ((transferTest K h).obj A))) x y hx hy
  | tmul b s =>
    rw [scalarCover_tmul]
    exact scalarCover_tmul k A b s

variable {k} [Finite I] [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y]
  [Module.Finite ℤ Y] [P.IsReduced] {b : P.Base}

theorem scalarCover_bijective (hg : GoodCharacteristic k b) :
    Function.Bijective (scalarCover k A) := by
  let : Algebra (toralInvariants k P) A := Algebra.compHom A (invariantScalarMap k K P)
  let e := Algebra.TensorProduct.comm (toralInvariants k P) (toralAlgebra k X) A
  let e' := Algebra.TensorProduct.comm (toralInvariants K P) A (toralAlgebra K X)
  refine e'.bijective.comp ((bijective_of_spanning (S := A) (invariantScalarMap k K P)
    (toralScalarMap k K X)
    (fun _ => rfl) (fun _ => rfl) (toralCoverFree k I X Y P b hg).some
    (toralCoverFree K I X Y P b (Local.goodCharacteristic_extension hg)).some ?_).comp e.bijective)
  obtain ⟨d, hd⟩ := toralAlgebra_scalarExtension k K X
  intro y s
  obtain ⟨t, rfl⟩ := d.surjective y
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by rw [map_add, hu, hv, map_add, TensorProduct.tmul_add]⟩
  | tmul r x =>
    let a := algebraMap K (toralInvariants K P) r
    refine ⟨(a • s) ⊗ₜ[toralInvariants k P] x, ?_⟩
    rw [onCoefficients_tmul, TensorProduct.smul_tmul, hd]
    rfl

/-- The canonical ring isomorphism on a test over the extended field. -/
def scalarCoverEquiv (hg : GoodCharacteristic k b) :
    coverRing k P ((scalarTest k K P).obj A) ≃+* coverRing K P A :=
  RingEquiv.ofBijective (scalarCover k A) (scalarCover_bijective A hg)

end Langlands.Ngo.Cameral
