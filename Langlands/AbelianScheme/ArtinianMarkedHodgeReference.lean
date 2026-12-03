import Langlands.AbelianScheme.ArtinianConstantCohomologyComposition
import Langlands.AbelianScheme.ArtinianMarkedHodgeScalar

/-! # Changing the reference of a marked Hodge step -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham
open scoped Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option quotPrecheck false

namespace Langlands.AbelianScheme

section ChangeReference

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  {I : Ideal R} (hI : I * I = ⊥)
  {A B C : AbelianScheme (Spec (CommRingCat.of R))}
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  (W : Scheme.AffineOpenCover.{u} C.X.left) [Finite U.I₀] [Finite V.I₀] [Finite W.I₀]

/-- Composing a marking with a reference isomorphism pulls the marked step
back along the contravariant corrected cohomology comparison. -/
theorem markedHodgeF1_trans_reference
    (e : Rationalization.of (quotientBaseChange I A) ≅ Rationalization.of (quotientBaseChange I B))
    (c : Rationalization.of (quotientBaseChange I B) ≅ Rationalization.of (quotientBaseChange I C)) :
    markedHodgeF1 hI U W (e ≪≫ c) =
      (markedHodgeF1 hI U V e).comap (deRhamRationalPullback hI V W c.hom) := by
  unfold markedHodgeF1
  rw [← Submodule.comap_comp]
  congr 1
  exact deRhamRationalPullback_comp hI U V W e.hom c.hom

end ChangeReference

section Scalar

variable {k R T : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra k R] [Algebra k T]
  [Algebra R T] [IsScalarTower k R T] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  [IsLocalRing T] [IsArtinianRing T] [Algebra ℚ T] [IsScalarTower ℚ R T]
  {I : Ideal R} {J : Ideal T} (hIJ : I ≤ J.comap (algebraMap R T)) (hI : I * I = ⊥) (hJ : J * J = ⊥)
  (A : AbelianScheme (Spec (CommRingCat.of k))) (U : Scheme.AffineOpenCover.{u} A.X.left)
  [Finite U.I₀] {B : AbelianScheme (Spec (CommRingCat.of R))}
  (V : Scheme.AffineOpenCover.{u} B.X.left) [Finite V.I₀]

local notation "fR" => scalarStructure A.X.hom R
local notation "UR" => scalarAffineCover A.X.hom R U
local notation "UT" => scalarAffineCover A.X.hom T U
local notation "URT" => scalarAffineCover (scalarStructure A.X.hom R) T (scalarAffineCover A.X.hom R U)
local notation "VT" => scalarAffineCover B.X.hom T V
local notation "AR" => (baseChange (scalarBaseMap (R := k) R)).obj A
local notation "AT" => (baseChange (scalarBaseMap (R := k) T)).obj A
local notation "ART" => (baseChange (scalarBaseMap (R := R) T)).obj AR
local notation "BT" => (baseChange (scalarBaseMap (R := R) T)).obj B

/-- The constant scalar-composition comparison on the square-zero reductions. -/
def scalarCompReductionIso :
    Rationalization.of (quotientBaseChange J ART) ≅ Rationalization.of (quotientBaseChange J AT) :=
  (rationalization (Spec (CommRingCat.of (T ⧸ J)))).mapIso
    ((baseChange (quotientBaseMap J)).mapIso (scalarBaseChangeCompIso (R := R) (T := T) A))

local notation "c" => scalarCompReductionIso (R := R) (T := T) (J := J) A

/-- The scalar extension of a mark, expressed on the direct constant reference. -/
abbrev scalarDirectMark
    (e : Rationalization.of (quotientBaseChange I B) ≅ Rationalization.of (quotientBaseChange I AR)) :
    Rationalization.of (quotientBaseChange J BT) ≅ Rationalization.of (quotientBaseChange J AT) :=
  scalarQuotientIso0 (A := B) (B := AR) hIJ e ≪≫ c

/-- Under scalar change, the direct reference step pulls back to the span
of the images of the original step in the successive constant reference. -/
theorem markedHodgeF1_scalar_direct
    (e : Rationalization.of (quotientBaseChange I B) ≅ Rationalization.of (quotientBaseChange I AR)) :
    (markedHodgeF1 (A := BT) (B := AT) hJ VT UT (scalarDirectMark hIJ A e)).map
        (scalarCompPullbackH1 (R := R) (T := T) A U) =
      Submodule.span T (scalarPullbackH1 (AR).X.hom T UR ''
        (markedHodgeF1 (A := B) (B := AR) hI V UR e).carrier) := by
  let eT := scalarQuotientIso0 (A := B) (B := AR) hIJ e
  let L := deRhamRationalPullbackEquiv (A := ART) (B := AT) hJ URT UT c
  have hStep := markedHodgeF1_trans_reference (A := BT) (B := ART) (C := AT) hJ VT URT UT eT c
  have hSpan := markedHodgeF1_scalar_eq_span (A := B) (B := AR) V UR hIJ hI hJ e
  have he : L.toLinearMap = scalarCompPullbackH1 (R := R) (T := T) A U := by
    rw [scalarCompPullbackH1_eq_deRhamPullback A U hJ]
    exact deRhamRationalPullback_ofHom (A := ART) (B := AT) hJ URT UT _
  let M := markedHodgeF1 (A := BT) (B := ART) hJ VT URT eT
  have hStep' : markedHodgeF1 (A := BT) (B := AT) hJ VT UT (eT ≪≫ c) =
      M.comap L.toLinearMap := hStep
  calc
    _ = (M.comap L.toLinearMap).map (scalarCompPullbackH1 (R := R) (T := T) A U) :=
      congrArg (Submodule.map (scalarCompPullbackH1 (R := R) (T := T) A U)) hStep'
    _ = M := by
      rw [← he]
      exact Submodule.map_comap_eq_of_surjective L.surjective M
    _ = _ := hSpan.symm

end Scalar

end Langlands.AbelianScheme
