import Langlands.AbelianScheme.ArtinianDeRhamScalarNaturality
import Langlands.AbelianScheme.RationalHodgeMorphismLifting
import Langlands.AbelianScheme.ArtinianDeRhamBaseChange

/-! # Scalar extension of a marked Hodge step -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

namespace Langlands.AbelianScheme

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
  {A B : AbelianScheme (Spec (CommRingCat.of R))}
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀] [Finite V.I₀]

local notation "U'" => scalarAffineCover A.X.hom T U
local notation "V'" => scalarAffineCover B.X.hom T V

variable [IsLocalRing R] [Algebra ℚ R]

/-- The first Hodge step on a scalar-extended cover is spanned over the new
ring by the images of the original closed-form classes. -/
theorem scalarHodgeF1_eq_span :
    Submodule.span T (scalarPullbackH1 A.X.hom T U ''
      (hodgeF1 A.X.hom U : Set (H1 A.X.hom U))) =
        hodgeF1 (scalarStructure A.X.hom T) U' := by
  let S := (baseChange (scalarBaseMap (R := R) T)).obj A
  let : IsIso A.X.hom.appTop := Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions
    _ _ _ inferInstance inferInstance inferInstance ⊤
  let : IsIso (scalarStructure A.X.hom T).appTop :=
    Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions _ _ _
      (show Smooth S.X.hom from inferInstance) (show IsProper S.X.hom from inferInstance)
      (show GeometricallyConnected S.X.hom from inferInstance) ⊤
  obtain ⟨κ, hκ, frame, hframe⟩ := exists_hodgeFrame_closed A U
  let := hκ
  let C := closedFormBasisOfFrame A.X.hom U frame hframe
  have hSurj : Function.Surjective (scalarClosedFormsMap A.X.hom T U) := by
    rw [← closedFormsScalarEquiv_toLinearMap _ _ _ C]
    exact (closedFormsScalarEquiv A.X.hom T U C).surjective
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, rfl⟩ := hx
    rw [scalarPullbackH1_closedFormClass]
    exact ⟨_, rfl⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨z', rfl⟩ := hSurj z
    induction z' using TensorProduct.inductionOn with
    | tmul t w =>
      rw [scalarClosedFormsMap_tmul, map_smul, ← scalarPullbackH1_closedFormClass]
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨_, ⟨w, rfl⟩, rfl⟩
    | add z w hz hw =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hz hw

variable {I : Ideal R} {J : Ideal T} (hIJ : I ≤ J.comap (algebraMap R T))

local notation "A₀" => quotientBaseChange I A
local notation "B₀" => quotientBaseChange I B
set_option quotPrecheck false in
local notation "A'" => (baseChange (scalarBaseMap (R := R) T)).obj A
set_option quotPrecheck false in
local notation "B'" => (baseChange (scalarBaseMap (R := R) T)).obj B
local notation "A₀'" => quotientBaseChange J A'
local notation "B₀'" => quotientBaseChange J B'
local notation "rat" => rationalization (Spec (CommRingCat.of (T ⧸ J)))

/-- Transport a rational mark through the scalar comparison of reductions. -/
def scalarQuotientIso0 (e : Rationalization.of A₀ ≅ Rationalization.of B₀) :
    Rationalization.of A₀' ≅ Rationalization.of B₀' :=
  (((rat).mapIso (scalarQuotientIso hIJ A)) ≪≫
      (rationalBaseChange (scalarQuotientBaseMap hIJ)).mapIso e) ≪≫
    ((rat).mapIso (scalarQuotientIso hIJ B)).symm

omit [IsLocalRing R] [Algebra ℚ R] in
@[simp]
theorem scalarQuotientIso0_hom (e : Rationalization.of A₀ ≅ Rationalization.of B₀) :
    (scalarQuotientIso0 hIJ e).hom = scalarQuotientHom0 hIJ e.hom := rfl

variable [IsArtinianRing R] [IsLocalRing T] [IsArtinianRing T] [Algebra ℚ T] [IsScalarTower ℚ R T]
  (hI : I * I = ⊥) (hJ : J * J = ⊥)

/-- Transporting a marked Hodge step after scalar change gives the span of
the scalar images of the original transported step. -/
theorem markedHodgeF1_scalar_eq_span (e : Rationalization.of A₀ ≅ Rationalization.of B₀) :
    Submodule.span T (scalarPullbackH1 B.X.hom T V ''
      (markedHodgeF1 hI U V e : Set (H1 B.X.hom V))) =
        markedHodgeF1 hJ U' V' (scalarQuotientIso0 hIJ e) := by
  let E := deRhamRationalPullbackEquiv hI U V e
  let E' : H1 (scalarStructure B.X.hom T) V' ≃ₗ[T] H1 (scalarStructure A.X.hom T) U' :=
    deRhamRationalPullbackEquiv (A := A') (B := B') hJ U' V' (scalarQuotientIso0 hIJ e)
  apply Submodule.map_injective_of_injective E'.injective
  change (Submodule.span T (scalarPullbackH1 B.X.hom T V ''
    (markedHodgeF1 hI U V e : Set (H1 B.X.hom V)))).map E'.toLinearMap =
      ((hodgeF1 (scalarStructure A.X.hom T) U').comap E'.toLinearMap).map E'.toLinearMap
  rw [Submodule.map_span, Submodule.map_comap_eq_of_surjective E'.surjective]
  have he : E' ∘ scalarPullbackH1 B.X.hom T V = scalarPullbackH1 A.X.hom T U ∘ E := by
    funext z
    change deRhamRationalPullback (A := A') (B := B') hJ U' V' (scalarQuotientIso0 hIJ e).hom
      (scalarPullbackH1 B.X.hom T V z) = _
    rw [scalarQuotientIso0_hom]
    exact (scalarPullbackH1_deRhamRationalPullback hIJ hI hJ U V e.hom z).symm
  have hE : E '' (markedHodgeF1 hI U V e : Set (H1 B.X.hom V)) = (hodgeF1 A.X.hom U : Set _) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hx
      obtain ⟨z, rfl⟩ := E.surjective x
      exact ⟨z, hx, rfl⟩
  rw [Set.image_image]
  change Submodule.span T ((E' ∘ scalarPullbackH1 B.X.hom T V) ''
    (markedHodgeF1 hI U V e : Set (H1 B.X.hom V))) = _
  rw [he]
  calc
    _ = Submodule.span T (scalarPullbackH1 A.X.hom T U ''
        (E '' (markedHodgeF1 hI U V e : Set (H1 B.X.hom V)))) :=
      congrArg (Submodule.span T) (Set.image_image (scalarPullbackH1 A.X.hom T U) E
        (markedHodgeF1 hI U V e : Set (H1 B.X.hom V))).symm
    _ = _ := by rw [hE, scalarHodgeF1_eq_span]

end Langlands.AbelianScheme
