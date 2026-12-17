import Langlands.Ngo.Nonstandard.PairedWeylTwist
import Langlands.Ngo.CameralTorus

/-! # Transport of cameral lifts along a comparison of covers -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard

universe u v i j y z

variable {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
  {R : Type u} [CommRing R] {S Z : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of R)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
  (M : ToralTwist f ρ a) (N : ToralTwist f ρ b)
  (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle)
  {r : Z ⟶ S} (c : Over.mk r ⟶ M.base.bundle) {T U : Over Z}

open ToralTwist

/-- The cameral covers of corresponding parameters have naturally equivalent lift functors. -/
def cameralLiftEquiv (sq : g.hom ≫ N.cover = M.cover ≫ h.hom) (T : Over Z) :
    LiftOver c T ≃ LiftOver (c ≫ h.hom) T where
  toFun x := ⟨x.val ≫ g.hom, by
    rw [Category.assoc, sq, ← Category.assoc, x.property, parameter, parameter, Category.assoc]⟩
  invFun y := ⟨y.val ≫ g.inv, by
    apply (cancel_mono h.hom).mp
    rw [Category.assoc, ← sq, Category.assoc, Iso.inv_hom_id_assoc, y.property, parameter, parameter,
      Category.assoc]⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv y := by apply Subtype.ext; simp

@[simp] theorem cameralLiftEquiv_val (sq : g.hom ≫ N.cover = M.cover ≫ h.hom)
    (x : LiftOver c T) : (cameralLiftEquiv M N g h c sq T x).val = x.val ≫ g.hom := rfl

/-- Transport commutes with restriction to smaller test schemes. -/
theorem cameralLiftEquiv_restrict (sq : g.hom ≫ N.cover = M.cover ≫ h.hom)
    (m : U ⟶ T) (x : LiftOver c T) :
    cameralLiftEquiv M N g h c sq U (restrictLift m x) =
      restrictLift m (cameralLiftEquiv M N g h c sq T x) :=
  Subtype.ext (Category.assoc _ _ _)

attribute [local instance] finite_weylGroup

/-- With equivariant Cartan comparison, moving the first lift and transporting it
has the same effect as moving the second lift by the corresponding Weyl label. -/
theorem cameralLiftEquiv_move (sq : g.hom ≫ N.cover = M.cover ≫ h.hom)
    (W : M.Weyl) (V : N.Weyl) (e : A.datum.weylGroup ≃* B.datum.weylGroup)
    (p : W.group ≅ V.group) (hp : IsWeylTwistIso (A := A) (B := B) e W V p)
    (hg : ∀ {L : Over S} (w : L ⟶ W.group.X) (x : L ⟶ M.space.bundle),
      W.action.act w x ≫ g.hom = V.action.act (w ≫ p.hom.hom.hom) (x ≫ g.hom))
    (s : ρ.F.obj (op ((Over.map r).obj T))) (x : LiftOver c T)
    (q : A.datum.weylGroup ⋊[weylAction a] D) :
    cameralLiftEquiv M N g h c sq T (W.moveLift s x q) =
      V.moveLift s (cameralLiftEquiv M N g h c sq T x) ⟨e q.left, q.right⟩ := by
  apply Subtype.ext
  simp only [cameralLiftEquiv_val, Weyl.moveLift, hg]
  rw [hp s q.left⁻¹, map_inv]

section Evaluation

variable {M N c} {d : Over.mk r ⟶ N.base.bundle} {W : M.Weyl} {V : N.Weyl}
  (J : CameralTorus W c) (K : CameralTorus V d) (l : B.X →ₗ[ℤ] A.X)

/-- In two evaluation charts pull characters back by `l`. -/
def cameralMap (s : ρ.F.obj (op ((Over.map r).obj T))) (x : LiftOver c T) (y : LiftOver d T) :
    (T ⟶ J.group.X) →* (T ⟶ K.group.X) :=
  (K.eval s y).symm.toMonoidHom.comp
    ((MonoidHom.compHom' l.toAddMonoidHom.toMultiplicative).comp (J.eval s x).toMonoidHom)

@[simp] theorem eval_cameralMap (s : ρ.F.obj (op ((Over.map r).obj T)))
    (x : LiftOver c T) (y : LiftOver d T) (t : T ⟶ J.group.X) (χ : B.X) :
    K.eval s y (cameralMap J K l s x y t) (Multiplicative.ofAdd χ) =
      J.eval s x t (Multiplicative.ofAdd (l χ)) := by
  unfold cameralMap
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  rfl

theorem cameralMap_restrict (m : U ⟶ T) (s : ρ.F.obj (op ((Over.map r).obj T)))
    (x : LiftOver c T) (y : LiftOver d T) (t : T ⟶ J.group.X) :
    cameralMap J K l (ρ.F.map ((Over.map r).map m).op s)
      (restrictLift m x) (restrictLift m y) (m ≫ t) = m ≫ cameralMap J K l s x y t := by
  apply (K.eval (ρ.F.map ((Over.map r).map m).op s) (restrictLift m y)).injective
  apply MonoidHom.ext
  intro χ
  rw [show χ = Multiplicative.ofAdd χ.toAdd from rfl]
  rw [eval_cameralMap, J.naturality, K.naturality, eval_cameralMap]

/-- An intertwining map on characters gives the same map of points in translated charts. -/
theorem cameralMap_change (s : ρ.F.obj (op ((Over.map r).obj T)))
    (x : LiftOver c T) (y : LiftOver d T) (q : A.datum.weylGroup ⋊[weylAction a] D)
    (w : B.datum.weylGroup)
    (hl : ∀ χ, (weylLift a q).weightEquiv (l χ) =
      l ((weylLift b ⟨w, q.right⟩).weightEquiv χ)) :
    cameralMap J K l (ρ.act s (LocallyConstant.const T.left q.right))
      (W.moveLift s x q) (V.moveLift s y ⟨w, q.right⟩) = cameralMap J K l s x y := by
  apply MonoidHom.ext
  intro t
  apply (K.eval (ρ.act s (LocallyConstant.const T.left q.right))
    (V.moveLift s y ⟨w, q.right⟩)).injective
  apply MonoidHom.ext
  intro χ
  rw [show χ = Multiplicative.ofAdd χ.toAdd from rfl]
  rw [eval_cameralMap, J.change, K.change s y ⟨w, q.right⟩, eval_cameralMap, hl]

/-- A composite equal to multiplication by `n` on characters induces the `n`th power
on points of the first torus. -/
theorem cameralMap_pow (m : A.X →ₗ[ℤ] B.X) (n : ℕ) (hl : ∀ χ, l (m χ) = n • χ)
    (s : ρ.F.obj (op ((Over.map r).obj T))) (x : LiftOver c T) (y : LiftOver d T)
    (t : T ⟶ J.group.X) :
    cameralMap K J m s y x (cameralMap J K l s x y t) = t ^ n := by
  apply (J.eval s x).injective
  apply MonoidHom.ext
  intro χ
  rw [show χ = Multiplicative.ofAdd χ.toAdd from rfl]
  rw [eval_cameralMap, eval_cameralMap, hl, map_pow, MonoidHom.pow_apply,
    ← map_pow, ofAdd_nsmul]

end Evaluation

end Langlands.Ngo.Nonstandard
