import Langlands.Ngo.CameralFibrePoints
import Langlands.Ngo.CameralComparison
import Langlands.Ngo.CameralPointTransport
import Langlands.Ngo.PinnedCharacteristic
import Langlands.GroupScheme.Lie.VectorActionProof

/-! # Change of the split stabilizer point under a pinned automorphism -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj
universe u v z

namespace Langlands.Ngo.Cameral

section Tests
variable {k : Type u} [Field k] {I : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y} (d : P.Aut)
  (A : Test k P)

/-- Change the structure map of the test by the action on the quotient. -/
def turnTest : Test k P :=
  letI := ((algebraMap (toralInvariants k P) A).comp
    (invariantTransport k P d⁻¹).toRingHom).toAlgebra
  CommAlgCat.of (CommRingCat.of (toralInvariants k P)) A

theorem turn_over : OverEquiv (A := turnTest d A) (C := A) d.symm (RingEquiv.refl A) := by
  intro r
  rfl

variable {A} {B : Test k P}

def turnMap (f : A ⟶ B) : turnTest d A ⟶ turnTest d B :=
  let φ := f.hom.toRingHom
  have hf : ∀ r, φ (algebraMap (toralInvariants k P) A r) = algebraMap (toralInvariants k P) B r :=
    f.hom.commutes
  letI := ((algebraMap (toralInvariants k P) A).comp
    (invariantTransport k P d⁻¹).toRingHom).toAlgebra
  letI := ((algebraMap (toralInvariants k P) B).comp
    (invariantTransport k P d⁻¹).toRingHom).toAlgebra
  CommAlgCat.ofHom (show A →ₐ[toralInvariants k P] B from
    { φ with commutes' := fun r => hf (invariantTransport k P d⁻¹ r) })

end Tests

section Points
variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}

local notation "S₀" => toralInvariants k p.rootDatum
local notation "J" => regularCentralizer (adjointAction G) ε
local notation "ιJ" => regularCentralizerInclusion (adjointAction G) ε

/-- The ambient group morphism underlying a point over a bundled test. -/
def underlying {A : Test k p.rootDatum} (a : affinePoints J A) :
    Spec (CommRingCat.of A) ⟶ G.X.left :=
  (a ≫ (ιJ).hom.hom).left ≫ pullback.fst G.X.hom (toralBase k p.rootDatum).hom

theorem underlying_injective (A : Test k p.rootDatum) :
    Function.Injective (underlying (ε := ε) (A := A)) := by
  have : IsAffineHom (vectorScheme G).hom := (vectorPoints_spec G).1
  exact Fibre.raw_injective (adjointAction G) ε ((algSpec (CommRingCat.of S₀)).obj (op A))

theorem underlying_map {A B : Test k p.rootDatum} (f : A ⟶ B) (a : affinePoints J A) :
    underlying (ε := ε) ((affinePointFunctor J).map f a) =
      Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫ underlying (ε := ε) a := by
  unfold underlying
  rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc]
  rfl

variable (d : p.basedRootDatumAut)

theorem adjoint_pinned {A : Type u} [CommRing A] [Algebra k A] (g : Lie.AffinePoints G A)
    (x : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)) ⟶ vectorScheme G) :
    (adjointAction G).act (g ≫ (p.basedRootDatumAutLift d).asIso.hom.hom.hom)
        (x ≫ vectorMap (p.basedRootDatumAutLift d).asIso.hom) =
      (adjointAction G).act g x ≫ vectorMap (p.basedRootDatumAutLift d).asIso.hom := by
  obtain ⟨y, rfl⟩ := (vectorPoints G A).surjective x
  rw [vectorPoints_vectorMap, adjointAction_act_vectorPoints, adjointAction_act_vectorPoints,
    vectorPoints_vectorMap, SplitExistence.targetMapLinear_adjoint]

variable (hε : (toralBaseTransport k p.rootDatum d.val).asIso.hom ≫ ε =
    ε ≫ vectorMap (p.basedRootDatumAutLift d).asIso.hom)

include hε in
theorem exists_turnPoint (A : Test k p.rootDatum) :
    ∃ m : affinePoints J A →* affinePoints J (turnTest d.val A),
      ∀ a, underlying (ε := ε) (m a) =
        underlying (ε := ε) a ≫ (p.basedRootDatumAutLift d).asIso.hom.hom.hom.left := by
  let : Algebra k A := Algebra.compHom _ (algebraMap k S₀)
  have : IsScalarTower k S₀ A := IsScalarTower.of_algebraMap_eq' rfl
  have : IsAffineHom (vectorScheme G).hom := (vectorPoints_spec G).1
  let v := (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k S₀ A)).op
  let v' := (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
    ((IsScalarTower.toAlgHom k S₀ A).comp (invariantTransport k p.rootDatum d.val⁻¹))).op
  have he : v' = v ≫ (toralBaseTransport k p.rootDatum d.val).asIso.hom := by
    dsimp only [v, v']
    rw [toralBaseTransport_hom, ← Functor.map_comp]
    rfl
  exact Fibre.change (adjointAction G) ε v (p.basedRootDatumAutLift d).asIso.hom
    (vectorMap (p.basedRootDatumAutLift d).asIso.hom) (adjoint_pinned d) v'
    (by rw [he, Category.assoc, hε, Category.assoc])

/-- The pinned lift applied to the underlying group element of a point. -/
def turnPoint (h : (toralBaseTransport k p.rootDatum d.val).asIso.hom ≫ ε =
    ε ≫ vectorMap (p.basedRootDatumAutLift d).asIso.hom)
    (A : Test k p.rootDatum) :
    affinePoints J A →* affinePoints J (turnTest d.val A) :=
  (exists_turnPoint d h A).choose

theorem underlying_turnPoint {A : Test k p.rootDatum} (a : affinePoints J A) :
    underlying (ε := ε) (turnPoint d hε A a) =
        underlying (ε := ε) a ≫ (p.basedRootDatumAutLift d).asIso.hom.hom.hom.left :=
  (exists_turnPoint d hε A).choose_spec a

theorem turnPoint_map {A B : Test k p.rootDatum} (f : A ⟶ B) (a : affinePoints J A) :
    turnPoint d hε B ((affinePointFunctor J).map f a) =
      (affinePointFunctor J).map (turnMap d.val f) (turnPoint d hε A a) := by
  apply underlying_injective (ε := ε)
  rw [underlying_turnPoint, underlying_map, underlying_map, underlying_turnPoint, Category.assoc]
  rfl

end Points
end Langlands.Ngo.Cameral
