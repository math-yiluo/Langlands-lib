import Langlands.Ngo.CameralTorus
import Langlands.Ngo.Endoscopy.GroupTwistProof
import Langlands.Ngo.EtaleTwistMapProof
import Langlands.GroupScheme.Torus.DiagonalizableIsoLift
import Langlands.GroupScheme.Torus.RelativeMultiplicativeTypeGeometry
import Langlands.GroupScheme.Torus.RelativeCommutativity

/-! # Descent of the torus along the torsor of frames and lifts -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.GroupScheme.RelativeMultiplicativeType
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.ToralTwist

universe u v w z

variable {D : Type v} [Group D] {B : Scheme.{u}} {X : Type u} [AddCommGroup X]
  {I : Type w} {Y : Type z} [AddCommGroup Y] {P : RootDatum I X Y}

/-- The left action on the diagonalizable group is dual to the inverse action on weights. -/
def torusAction (B : Scheme.{u}) (a : D →* P.Aut) : D →* Aut (diagonalizable B X) :=
  MonoidHom.mk' (fun q => .of (diagonalizableIso B (a q).weightEquiv.symm.toAddEquiv)) (by
    intro d e
    rw [map_mul]
    apply Aut.isoEquiv.injective
    apply Iso.ext
    change diagonalizableMap B _ = (diagonalizableMap B _) ≫ (diagonalizableMap B _)
    rw [diagonalizableMap_comp]
    apply congrArg (diagonalizableMap B)
    apply AddMonoidHom.ext
    intro x
    apply (a d * a e).weightEquiv.injective
    change (a d * a e).weightEquiv ((a d * a e).weightEquiv.symm x) =
      (a d).weightEquiv ((a e).weightEquiv ((a e).weightEquiv.symm ((a d).weightEquiv.symm x)))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])

namespace TorusDescent

variable {a : D →* P.Aut} {τ : EtaleRightTorsor B D}
  (J : TwistedGroup τ (torusAction B a))
  {U T : Over B}

/-- A frame identifies points of the descended torus with characters valued in units. -/
def eval (s : τ.F.obj (op T)) : (T ⟶ J.bundle.X) ≃* (Multiplicative X →* (Γ(T.left, ⊤))ˣ) :=
  (J.chart s).symm.trans (pointsEquiv B X T)

theorem naturality (m : U ⟶ T) (s : τ.F.obj (op T)) (y : T ⟶ J.bundle.X) (χ : X) :
    eval J (τ.F.map m.op s) (m ≫ y) (.ofAdd χ) =
      Units.map m.left.appTop.hom.toMonoidHom (eval J s y (.ofAdd χ)) := by
  obtain ⟨t, rfl⟩ := (J.chart s).surjective y
  rw [← J.naturality]
  simp only [eval, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, pointsEquiv_naturality]

theorem changeFrame (s : τ.F.obj (op T)) (q : D) (y : T ⟶ J.bundle.X) (χ : X) :
    eval J (τ.act s (LocallyConstant.const T.left q)) y (.ofAdd χ) =
      eval J s y (.ofAdd ((a q).weightEquiv χ)) := by
  obtain ⟨t, rfl⟩ := (J.chart (τ.act s (LocallyConstant.const T.left q))).surjective y
  simp only [eval, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rw [J.changeFrame, MulEquiv.symm_apply_apply]
  change _ = pointsEquiv B X T (t ≫ (diagonalizableMap B
    (a q).weightEquiv.symm.toAddEquiv.toAddMonoidHom).hom.hom) _
  rw [pointsEquiv_diagonalizableMap]
  change _ = pointsEquiv B X T t (.ofAdd ((a q).weightEquiv.symm ((a q).weightEquiv χ)))
  rw [LinearEquiv.symm_apply_apply]

theorem isTorus [Module.Free ℤ X] [Module.Finite ℤ X] : RelativeTorus.IsTorus J.bundle := by
  obtain ⟨𝒰, h⟩ := τ.locally_nonempty
  refine ⟨𝒰, fun i => ?_⟩
  exact IsSplitTorus.of_iso (J.chartIso (h i).some).symm
    ((isSplitTorus_diagonalizable B X).baseChange (𝒰.f i))

end TorusDescent

variable {S : Scheme.{u}} {ρ : EtaleRightTorsor S D}
  {R : Type u} [CommRing R] {f : S ⟶ Spec (CommRingCat.of R)}
  {a : D →* P.Aut} [Finite I] {A : ToralTwist f ρ a} {r : B ⟶ S}

attribute [local instance] finite_weylGroup

/-- A simultaneous frame and lift yield the evaluation charts through descent by `weylLift`. -/
theorem cameralTorus_of_frames [Module.Free ℤ X] [Module.Finite ℤ X]
    (H : AffineTwistStatement.{u,max u v w z})
    (W : A.Weyl) (c : Over.mk r ⟶ A.base.bundle)
    (τ : EtaleRightTorsor B (P.weylGroup ⋊[weylAction a] D))
    (fr : ∀ {T : Over B}, ρ.F.obj (op ((Over.map r).obj T)) → LiftOver c T → τ.F.obj (op T))
    (nat : ∀ {U T : Over B} (m : U ⟶ T) (s : ρ.F.obj (op ((Over.map r).obj T))) (x : LiftOver c T),
      τ.F.map m.op (fr s x) = fr (ρ.F.map ((Over.map r).map m).op s) (restrictLift m x))
    (chg : ∀ {T : Over B} (s : ρ.F.obj (op ((Over.map r).obj T))) (x : LiftOver c T)
      (q : P.weylGroup ⋊[weylAction a] D), τ.act (fr s x) (LocallyConstant.const T.left q) =
        fr (ρ.act s (LocallyConstant.const T.left q.right)) (W.moveLift s x q)) :
    Nonempty (CameralTorus W c) := by
  let := isAffineHom_diagonalizable B X
  obtain ⟨J, _⟩ := TwistedGroup.exists_of_descent H twistMap groupTwist τ
    (torusAction B (weylLift a))
  refine ⟨⟨(TorusDescent.isTorus J).commGroupScheme, TorusDescent.isTorus J,
    fun s x => TorusDescent.eval J (fr s x), ?_, ?_⟩⟩
  · intro U T m s x y χ
    rw [← nat]
    exact TorusDescent.naturality J m (fr s x) y χ
  · intro T s x q y χ
    rw [← chg]
    exact TorusDescent.changeFrame J (fr s x) q y χ

end Langlands.Ngo.ToralTwist
