import Langlands.Ngo.CameralWallTest

/-! # Testing extension with a specified lift to the toral cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped TensorProduct
universe u v
namespace Langlands.Ngo.Cameral.Wall
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] {ι : Type v} {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} {J : GroupScheme (Spec (CommRingCat.of (toralInvariants k P)))}
    (j : J.affinePointFunctor ⟶ fixed k P)
    {B U C : Type u} [CommRing B] [CommRing U] [CommRing C]

local notation "R" => toralInvariants k P
local notation "S" => toralAlgebra k X
local notation "D" => rootDiscriminant k P
local notation "obj" => CommAlgCat.of (CommRingCat.of R)

/-- The extension property for one map of test rings. -/
def CanLift [aB : Algebra R B] [aU : Algebra R U] (f : B →ₐ[R] U) : Prop :=
  ∀ a : fixedPoints k P (obj B), a ∈ rootPoints k P (obj B) →
  ∀ x : Lie.AffinePoints J U, j.app (obj U) x = (fixed k P).map (CommAlgCat.ofHom f) a →
    ∃ y : Lie.AffinePoints J B, Lie.affineMap J f y = x

private theorem change_algebra {aB aB' : Algebra R B} {aU aU' : Algebra R U}
    (hb : aB = aB') (hu : aU = aU')
    (f : letI := aB; letI := aU; B →ₐ[R] U)
    (f' : letI := aB'; letI := aU'; B →ₐ[R] U)
    (he : ∀ t : B, (letI := aB; letI := aU; f t) = (letI := aB'; letI := aU'; f' t))
    (h : CanLift j (aB := aB) (aU := aU) f) : CanLift j (aB := aB') (aU := aU') f' := by
  subst aB' aU'
  let := aB
  let := aU
  rwa [show f' = f from (AlgHom.ext he).symm]

/-- Evaluate the extension criterion on the toral lifts induced by a map from `C`. -/
theorem localLift_of_toral [Finite ι] [Algebra k C] (z : S →ₐ[k] C)
    (hl : ∀ (B U : Type u) [CommRing B] [CommRing U] [Algebra k B] [Algebra k U]
        (g : C →ₐ[k] B) (f : B →ₐ[k] U), Function.Injective f →
        IsUnit (f (g (z (D).val))) →
        let x := g.comp z
        letI := (x.comp (R).val).toRingHom.toAlgebra
        letI := ((f.comp x).comp (R).val).toRingHom.toAlgebra
        CanLift j ({f.toRingHom with commutes' := fun _ => rfl} : B →ₐ[R] U)) :
    letI := (z.comp (R).val).toRingHom.toAlgebra
    LocalLift j C := by
  let := (z.comp (R).val).toRingHom.toAlgebra
  intro B U _ _ aB aU g f hf hu
  let := Algebra.compHom B (algebraMap k R)
  let := Algebra.compHom U (algebraMap k R)
  have : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq fun r => (z.commutes r).symm
  have : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k R U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let x := (g.restrictScalars k).comp z
  let y := (f.restrictScalars k).comp x
  have hb : (x.comp (R).val).toRingHom.toAlgebra = aB := Algebra.algebra_ext _ _ (fun r => g.commutes r)
  have hu' : (y.comp (R).val).toRingHom.toAlgebra = aU := Algebra.algebra_ext _ _ fun r =>
    (congrArg f (g.commutes r)).trans (f.commutes r)
  have hd : IsUnit (f (g (z (D).val))) := by
    change IsUnit (f (g (algebraMap R C D)))
    rwa [g.commutes, f.commutes]
  exact change_algebra j hb hu' _ f (fun _ => rfl)
    (hl B U (g.restrictScalars k) (f.restrictScalars k) hf hd)

theorem eval_map [Algebra k B] [Algebra k U] (x : S →ₐ[k] B) (f : B →ₐ[k] U)
    (a : fixedPoints k P (testAt P x)) (m : Multiplicative X) :
    letI := (x.comp (R).val).toRingHom.toAlgebra
    letI := ((f.comp x).comp (R).val).toRingHom.toAlgebra
    let i : B →ₐ[R] U := {f.toRingHom with commutes' := fun _ => rfl}
    evaluation P (f.comp x) (((fixed k P).map (CommAlgCat.ofHom i) a).val m) =
      f (evaluation P x (a.val m)) := by
  let := (x.comp (R).val).toRingHom.toAlgebra
  let := ((f.comp x).comp (R).val).toRingHom.toAlgebra
  let i : B →ₐ[R] U := {f.toRingHom with commutes' := fun _ => rfl}
  let j := Algebra.TensorProduct.map (AlgHom.id R S) i
  let e : S ⊗[R] B →+* B := evaluation P x
  let e' : S ⊗[R] U →+* U := evaluation P (f.comp x)
  suffices ∀ z : S ⊗[R] B, e' (j z) = f (e z) from
    this (a.val m)
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul s b =>
    change evaluation P (f.comp x) (s ⊗ₜ[R] f b) = f (evaluation P x (s ⊗ₜ[R] b))
    rw [evaluation_tmul, evaluation_tmul, map_mul, AlgHom.comp_apply]
  | add z w hz hw => rw [map_add, map_add, map_add, map_add, hz, hw]

end Langlands.Ngo.Cameral.Wall
