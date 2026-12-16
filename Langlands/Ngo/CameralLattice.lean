import Langlands.Ngo.CameralTorus
import Langlands.GroupScheme.Absolute.CocharacterAveraging

/-! # Character and cocharacter charts of the cameral torus -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

universe u v w z

variable {D : Type v} [Group D] {S B : Scheme.{u}} {ρ : EtaleRightTorsor S D}
  {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X] {I : Type w} {Y : Type z}
  [AddCommGroup Y] {P : RootDatum I X Y} {f : S ⟶ Spec (CommRingCat.of R)}
  {a : D →* P.Aut} [Finite I] {A : ToralTwist f ρ a}

attribute [local instance] finite_weylGroup

namespace ToralTwist

variable {r : B ⟶ S} {T U V : Over B} {W : A.Weyl} {c : Over.mk r ⟶ A.base.bundle}

@[simp] theorem restrictLift_comp (m : V ⟶ U) (n : U ⟶ T) (x : LiftOver c T) :
    restrictLift m (restrictLift n x) = restrictLift (m ≫ n) x := by
  apply Subtype.ext
  simp only [restrictLift, Functor.map_comp, Category.assoc]

theorem Weyl.restrict_moveLift (W : A.Weyl) (m : U ⟶ T)
    (s : ρ.F.obj (op ((Over.map r).obj T))) (x : LiftOver c T)
    (q : P.weylGroup ⋊[weylAction a] D) :
    restrictLift m (W.moveLift s x q) =
      W.moveLift (ρ.F.map ((Over.map r).map m).op s) (restrictLift m x) q := by
  apply Subtype.ext
  simp only [restrictLift, moveLift, SchemeAction.naturality, W.naturality,
    ConstantFinite.comp_point]

namespace CameralTorus

variable (J : CameralTorus W c) (s : ρ.F.obj (op ((Over.map r).obj T))) (x : LiftOver c T)

/-- Evaluate in a specified frame and lift after restriction along `m`. -/
def coordinate (m : U ⟶ T) (y : U ⟶ J.group.X) (χ : X) : (Γ(U.left, ⊤))ˣ :=
  J.eval (ρ.F.map ((Over.map r).map m).op s) (restrictLift m x) y (Multiplicative.ofAdd χ)

theorem coordinate_comp (m : V ⟶ U) (n : U ⟶ T) (y : V ⟶ J.group.X) (χ : X) :
    J.coordinate s x (m ≫ n) y χ =
      J.coordinate (ρ.F.map ((Over.map r).map n).op s) (restrictLift n x) m y χ := by
  simp only [coordinate, Functor.map_comp, op_comp, ConcreteCategory.comp_apply, restrictLift_comp]

theorem coordinate_naturality (m : V ⟶ U) (n : U ⟶ T) (y : U ⟶ J.group.X) (χ : X) :
    J.coordinate s x (m ≫ n) (m ≫ y) χ =
      Units.map m.left.appTop.hom.toMonoidHom (J.coordinate s x n y χ) := by
  rw [coordinate_comp]
  exact J.naturality m _ _ y χ

theorem coordinate_change (q : P.weylGroup ⋊[weylAction a] D)
    (m : U ⟶ T) (y : U ⟶ J.group.X) (χ : X) :
    J.coordinate (ρ.act s (LocallyConstant.const T.left q.right)) (W.moveLift s x q) m y χ =
      J.coordinate s x m y ((weylLift a q).weightEquiv χ) := by
  unfold coordinate
  rw [ρ.restrict_act, W.restrict_moveLift]
  exact J.change _ _ q y χ

/-- The canonical projection of a test over the upper base onto the upper base,
viewed over the lower base. -/
def projection {Z : Scheme.{u}} (b : Z ⟶ B) (U : Over Z) : (Over.map b).obj U ⟶ Over.mk b :=
  Over.homMk U.hom rfl

variable {K : Type u} [Field K] (b : Spec (CommRingCat.of K) ⟶ B)

/-- An identification of the two lattices over a field, specified by evaluation
on all tests for the characters and by the pairing for the cocharacters. -/
structure LatticeChart (s : ρ.F.obj (op ((Over.map r).obj (Over.mk b))))
    (x : LiftOver c (Over.mk b)) where
  char : X ≃ₗ[ℤ] characterLattice ((CommGroupScheme.baseChange b).obj J.group)
  cochar : Y ≃ₗ[ℤ] cocharacterLattice ((CommGroupScheme.baseChange b).obj J.group)
  char_eval (U : Over (Spec (CommRingCat.of K)))
      (y : U ⟶ ((CommGroupScheme.baseChange b).obj J.group).X) (χ : X) :
    Gm.pointsEquiv _ U (y ≫ (CommGroupScheme.groupHom (char χ)).hom.hom) =
      J.coordinate s x (projection b U) (baseChangePointsEquiv b J.group.toGrp U y) χ
  pairing (χ : X) (ν : Y) :
    latticePairing _ (char χ) (cochar ν) = P.toLinearMap χ ν

namespace LatticeChart

variable {J b} {s : ρ.F.obj (op ((Over.map r).obj (Over.mk b)))}
  {x : LiftOver c (Over.mk b)} (L : J.LatticeChart b s x)

theorem cochar_ext {ν ν₂ : cocharacterLattice ((CommGroupScheme.baseChange b).obj J.group)}
    (h : ∀ χ, latticePairing _ (L.char χ) ν = latticePairing _ (L.char χ) ν₂) : ν = ν₂ := by
  obtain ⟨ν, rfl⟩ := L.cochar.surjective ν
  obtain ⟨ν₂, rfl⟩ := L.cochar.surjective ν₂
  apply congrArg L.cochar
  apply P.flip.toPerfPair.injective
  apply LinearMap.ext
  intro χ
  change P.toLinearMap χ ν = P.toLinearMap χ ν₂
  simpa only [L.pairing] using h χ

omit [Finite I] in
theorem pairing_action (e : P.Aut) (χ : X) (ν : Y) :
    P.toLinearMap (e.weightEquiv χ) (e.coweightEquiv.symm ν) = P.toLinearMap χ ν := by
  have h := RootPairing.Hom.weight_coweight_transpose_apply P P (e.coweightEquiv.symm ν) e.toHom
  rw [RootPairing.Equiv.coweightMap_coweightEquiv_symm] at h
  exact DFunLike.congr_fun h χ

variable (q : P.weylGroup ⋊[weylAction a] D)
  (L' : J.LatticeChart b (ρ.act s (LocallyConstant.const (Over.mk b).left q.right))
    (W.moveLift s x q))

theorem char_change (χ : X) : L'.char χ = L.char ((weylLift a q).weightEquiv χ) := by
  apply characterLattice.ext_points
  intro U y
  rw [L'.char_eval, L.char_eval, coordinate_change]

theorem cochar_change (ν : Y) : L'.cochar ν = L.cochar ((weylLift a q).coweightEquiv.symm ν) := by
  apply L.cochar_ext
  intro χ
  obtain ⟨χ, rfl⟩ := (weylLift a q).weightEquiv.surjective χ
  rw [L.pairing, pairing_action, ← L.char_change q L', L'.pairing]

end LatticeChart

section Galois

variable {F : Type u} [Field F] [Algebra F K] {r : Spec (CommRingCat.of F) ⟶ S}
  {c : Over.mk r ⟶ A.base.bundle} {J : CameralTorus W c}
  {s : ρ.F.obj (op ((Over.map r).obj (Over.mk (algebraBaseMap F K))))}
  {x : LiftOver c (Over.mk (algebraBaseMap F K))}

/-- The field automorphism viewed as a change of test over the ground field. -/
def fieldMap (σ : K ≃ₐ[F] K) : Over.mk (algebraBaseMap F K) ⟶ Over.mk (algebraBaseMap F K) :=
  Over.homMk (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)

/-- Changing the structure map of a test by `Spec σ` amounts to restricting the
frame and lift along `Spec σ` while retaining the original point. -/
theorem coordinate_descent (σ : K ≃ₐ[F] K) (U : Over (Spec (CommRingCat.of K)))
    (y : U ⟶ ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj J.group).X) (χ : X) :
    J.coordinate s x (projection (algebraBaseMap F K) ((Over.map (galoisBaseMap F K σ)).obj U))
      (baseChangePointsEquiv (algebraBaseMap F K) J.group.toGrp _
        (descentPoint (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
          J.group.toGrp U y)) χ =
    J.coordinate (ρ.F.map ((Over.map r).map (fieldMap σ)).op s) (restrictLift (fieldMap σ) x)
      (projection (algebraBaseMap F K) U)
      (baseChangePointsEquiv (algebraBaseMap F K) J.group.toGrp U y) χ := by
  let e := descentTestIso (algebraBaseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) U
  have he : projection (algebraBaseMap F K) ((Over.map (galoisBaseMap F K σ)).obj U) =
      e.inv ≫ projection (algebraBaseMap F K) U ≫ fieldMap σ := by
    apply Over.OverMorphism.ext
    change U.hom ≫ galoisBaseMap F K σ = 𝟙 _ ≫ U.hom ≫ galoisBaseMap F K σ
    rw [Category.id_comp]
  have hid : Units.map e.inv.left.appTop.hom.toMonoidHom =
      MonoidHom.id (Γ(U.left, ⊤))ˣ := by
    change Units.map (Scheme.Hom.appTop (𝟙 U.left)).hom.toMonoidHom = _
    simp
  rw [baseChangePointsEquiv_descentPoint, he, coordinate_naturality, hid, coordinate_comp]
  rfl

namespace LatticeChart

variable (L : J.LatticeChart (algebraBaseMap F K) s x)
  {π : (K ≃ₐ[F] K) →* P.weylGroup ⋊[weylAction a] D}
  (hπ : ∀ σ : K ≃ₐ[F] K, ρ.F.map ((Over.map r).map (fieldMap σ)).op s =
      ρ.act s (LocallyConstant.const (Over.mk (algebraBaseMap F K)).left (π σ).right) ∧
    (Over.map r).map (fieldMap σ) ≫ x.val = (W.moveLift s x (π σ)).val)

include hπ

theorem galois_char (σ : K ≃ₐ[F] K) (χ : X) :
    characterLattice.galoisRepresentation F K J.group σ (L.char χ) =
      L.char ((weylLift a (π σ)).weightEquiv χ) := by
  have hx : restrictLift (fieldMap σ) x = W.moveLift s x (π σ) := Subtype.ext (hπ σ).2
  apply characterLattice.ext_points
  intro U y
  rw [characterLattice.galoisRepresentation_points, L.char_eval, L.char_eval,
    coordinate_descent, (hπ σ).1, hx, coordinate_change]

theorem galois_cochar (σ : K ≃ₐ[F] K) (ν : Y) :
    cocharacterLattice.galoisRepresentation F K J.group σ (L.cochar ν) =
      L.cochar ((weylLift a (π σ)).coweightEquiv.symm ν) := by
  apply L.cochar_ext
  intro χ
  obtain ⟨χ, rfl⟩ := (weylLift a (π σ)).weightEquiv.surjective χ
  rw [L.pairing, pairing_action, ← L.galois_char hπ, latticePairing_galoisRepresentation, L.pairing]

end LatticeChart
end Galois
end CameralTorus
end ToralTwist

/-- At every framed field point with a lift, the evaluation charts come from
identifications of the full character and cocharacter lattices. -/
def CameralLatticeStatement : Prop :=
  ∀ {D : Type v} [Group D] {S B : Scheme.{u}} {ρ : EtaleRightTorsor S D}
    {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    {P : RootDatum I X Y} {f : S ⟶ Spec (CommRingCat.of R)} {a : D →* P.Aut}
    {A : ToralTwist f ρ a} {W : A.Weyl} {r : B ⟶ S} {c : Over.mk r ⟶ A.base.bundle}
    (J : ToralTwist.CameralTorus W c) {K : Type u} [Field K] (b : Spec (CommRingCat.of K) ⟶ B)
    (s : ρ.F.obj (op ((Over.map r).obj (Over.mk b)))) (x : ToralTwist.LiftOver c (Over.mk b)),
    Nonempty (J.LatticeChart b s x)

end Langlands.Ngo
