import Langlands.AbelianScheme.ArtinianDeRhamPullback
import Langlands.AbelianScheme.ConnectedEtaleRationalHomDescentProof
import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarComposition
import Langlands.AlgebraicGeometry.AffineCechDeRhamActualComposition

/-! # The constant reference cohomology under successive scalar extension -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.AbelianScheme.ConnectedEtaleRationalHomDescent
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option quotPrecheck false

namespace Langlands.AbelianScheme

variable {k R T : Type u} [CommRing k] [CommRing R] [CommRing T]
  [Algebra k R] [Algebra k T] [Algebra R T] [IsScalarTower k R T]
  (A : AbelianScheme (Spec (CommRingCat.of k)))

local notation "s" => scalarBaseMap (R := k) R
local notation "t" => scalarBaseMap (R := R) T
local notation "d" => scalarBaseMap (R := k) T
local notation "AR" => (baseChange s).obj A
local notation "AT" => (baseChange d).obj A
local notation "ART" => (baseChange t).obj ((baseChange s).obj A)

private theorem scalarBaseMap_comp_eq : t ≫ s = d := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (IsScalarTower.algebraMap_eq k R T).symm

/-- Successive scalar extensions compare to the direct extension, preserving
the projection to the original abelian scheme. -/
def scalarBaseChangeCompIso : ART ≅ AT :=
  (baseChangeCompIso s t A).symm ≪≫
    eqToIso (congrArg (fun b => (baseChange b).obj A) (scalarBaseMap_comp_eq (k := k) (R := R) (T := T)))

private def scalarCompSchemeHom :
    scalarScheme (scalarStructure A.X.hom R) T ⟶ scalarScheme A.X.hom T :=
  hom (scalarBaseChangeCompIso (k := k) (R := R) (T := T) A).hom

local notation "c" => scalarCompSchemeHom (R := R) (T := T) A

private theorem scalarCompSchemeHom_over :
    c ≫ scalarStructure A.X.hom T = scalarStructure (scalarStructure A.X.hom R) T :=
  (groupHom (scalarBaseChangeCompIso (k := k) (R := R) (T := T) A).hom).hom.hom.w

theorem scalarBaseChangeCompIso_projection :
    c ≫ scalarProjection A.X.hom T =
      scalarProjection (scalarStructure A.X.hom R) T ≫ scalarProjection A.X.hom R := by
  let e := scalarBaseMap_comp_eq (k := k) (R := R) (T := T)
  let p := congrArg (fun b => (baseChange b).obj A) e
  change hom ((baseChangeCompIso s t A).inv ≫ eqToHom p) ≫ scalarProjection A.X.hom T = _
  rw [hom_comp, Category.assoc, hom_eqToHom_fst e A p]
  exact hom_baseChangeCompIso_inv_fst s t A

variable (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]

local notation "UR" => scalarAffineCover A.X.hom R U
local notation "UT" => scalarAffineCover A.X.hom T U
local notation "URT" => scalarAffineCover (scalarStructure A.X.hom R) T (scalarAffineCover A.X.hom R U)
local notation "fRT" => scalarStructure (scalarStructure A.X.hom R) T
local notation "fT" => scalarStructure A.X.hom T
local notation "hCov" => scalarAffineCover_comp_le A.X.hom R T U c
  (scalarBaseChangeCompIso_projection A)
local notation "hc" => scalarCompSchemeHom_over (R := R) (T := T) A

/-- The ordinary cohomology pullback of the canonical comparison, on the
inverse-image covers of the direct and successive scalar extensions. -/
def scalarCompPullbackH1 : H1 fT UT →ₗ[T] H1 fRT URT :=
  schemePullbackH1 (U := URT) (V := UT) c hc id hCov

theorem scalarCompPullbackH1_apply (z : H1 A.X.hom U) :
    scalarCompPullbackH1 (R := R) (T := T) A U (scalarPullbackH1 A.X.hom T U z) =
      scalarPullbackH1 (scalarStructure A.X.hom R) T UR (scalarPullbackH1 A.X.hom R U z) :=
  schemePullbackH1_scalar_comp A.X.hom R T U c hc
    (scalarBaseChangeCompIso_projection A) z

/-- Scalar coordinates send a scalar map to applying the ring map in the
first factor of the tensor product. -/
theorem scalarDeRhamH1Map_scalar_comp (z : R ⊗[k] H1 A.X.hom U) :
    scalarCompPullbackH1 (R := R) (T := T) A U
      (scalarDeRhamH1Map A.X.hom T U
        (TensorProduct.map (IsScalarTower.toAlgHom k R T).toLinearMap LinearMap.id z)) =
      scalarPullbackH1 (scalarStructure A.X.hom R) T UR (scalarDeRhamH1Map A.X.hom R U z) := by
  induction z using TensorProduct.inductionOn with
  | tmul r z =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, scalarDeRhamH1Map_tmul,
      scalarDeRhamH1Map_tmul, LinearMap.map_smul, LinearMap.map_smulₛₗ, scalarCompPullbackH1_apply]
    rfl
  | add z w hz hw => simp only [map_add, hz, hw]

section Reduction

variable {T' : Type u} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [Algebra ℚ T']
  {J : Ideal T'} (hJ : J * J = ⊥)
  {B C : AbelianScheme (Spec (CommRingCat.of T'))}
  (V : Scheme.AffineOpenCover.{u} B.X.left) (W : Scheme.AffineOpenCover.{u} C.X.left)
  [Finite V.I₀] [Finite W.I₀]

/-- On compatible affine covers, a homomorphism computes the corrected
de Rham pullback of its reduction by its ordinary pullback. -/
theorem deRhamPullbackH1_baseChange_eq_ordinary (a : B ⟶ C)
    (α : V.I₀ → W.I₀) (hα : ∀ i, coverOpens V i ≤ hom a ⁻¹ᵁ coverOpens W (α i)) :
    deRhamPullbackH1 (A := B) (B := C) hJ V W ((baseChange (quotientBaseMap J)).map a) =
      schemePullbackH1 (U := V) (V := W) (hom a) (groupHom a).hom.hom.w α hα := by
  let q := quotientBaseMap J
  let a₀ := (baseChange q).map a
  have hm : quotientReductionMap B.X.hom J ≫ hom a =
      hom a₀ ≫ quotientReductionMap C.X.hom J := (hom_baseChange_map_fst q a).symm
  have hα₀ (i : V.I₀) :
      quotientReductionMap B.X.hom J ⁻¹ᵁ coverOpens V i ≤
        (hom a₀ ≫ quotientReductionMap C.X.hom J) ⁻¹ᵁ coverOpens W (α i) := by
    rw [← hm, Scheme.Hom.comp_preimage]
    exact (quotientReductionMap B.X.hom J).preimage_mono (hα i)
  let charts : CompatibleDeRhamCharts a₀ V W := ⟨α, hα₀⟩
  rw [deRhamPullbackH1_eq_of_compatible hJ V W a₀ charts]
  exact reductionPullbackH1_eq_schemePullbackH1 J hJ (hom a) _ α hα _ _ hm

end Reduction

/-- The corrected comparison for the reduction of the constant scalar
comparison is its ordinary cohomology map. -/
theorem scalarCompPullbackH1_eq_deRhamPullback [IsLocalRing T] [IsArtinianRing T] [Algebra ℚ T]
    {J : Ideal T} (hJ : J * J = ⊥) :
    scalarCompPullbackH1 (R := R) (T := T) A U =
      deRhamPullbackH1 (A := ART) (B := AT) hJ URT UT
        ((baseChange (quotientBaseMap J)).map (scalarBaseChangeCompIso (R := R) (T := T) A).hom) := by
  exact (deRhamPullbackH1_baseChange_eq_ordinary (B := ART) (C := AT) hJ URT UT
    (scalarBaseChangeCompIso (R := R) (T := T) A).hom id hCov).symm

end Langlands.AbelianScheme
