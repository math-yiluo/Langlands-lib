import Langlands.AbelianScheme.ArtinianDeRhamBaseChange
import Langlands.Algebra.IdealTensorRelation

/-! # Reduction of degree-one de Rham cohomology and its Hodge step -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.Algebra.IdealTensorRelation (exists_eq_one_tmul one_tmul_eq_zero_iff)
open scoped TensorProduct CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 660000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  (B : AbelianScheme (Spec (CommRingCat.of R))) (U : Scheme.AffineOpenCover.{u} B.X.left) [Finite U.I₀]
  (I : Ideal R) (hI : I * I = ⊥)

local notation "T" => R ⧸ I
local notation "f'" => scalarStructure B.X.hom T
local notation "U'" => scalarAffineCover B.X.hom T U

omit [IsArtinianRing R] [Algebra ℚ R] in
include hI in
private lemma local_of_squareZero_quotient : IsLocalRing T := by
  have hne : I ≠ ⊤ := by
    intro h
    have h₁ : (1 : R) ∈ I := h.symm ▸ Submodule.mem_top
    have h₀ := Ideal.mul_mem_mul h₁ h₁
    rw [one_mul, hI, Ideal.mem_bot] at h₀
    exact one_ne_zero h₀
  let : Nontrivial T := Ideal.Quotient.nontrivial_iff.mpr hne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

omit [IsArtinianRing R] [Finite U.I₀] in
/-- Every compatible closed form on the inverse-image cover of the quotient
lifts to a compatible closed form on the original abelian scheme. -/
theorem quotientPullClosedForms_surjective : Function.Surjective (scalarPullClosedForms B.X.hom T U) := by
  let : IsIso B.X.hom.appTop := Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions
    _ _ _ inferInstance inferInstance inferInstance ⊤
  let B' := (baseChange (quotientBaseMap I)).obj B
  let : IsIso (scalarStructure B.X.hom T).appTop :=
    Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions _ _ _
      (show Smooth B'.X.hom from inferInstance) (show IsProper B'.X.hom from inferInstance)
      (show GeometricallyConnected B'.X.hom from inferInstance) ⊤
  obtain ⟨κ, hκ, frame, hframe⟩ := exists_hodgeFrame_closed B U
  let := hκ
  let e := closedFormBasisOfFrame B.X.hom U frame hframe
  intro y
  obtain ⟨x, hx⟩ := (closedFormsScalarEquiv B.X.hom T U e).surjective y
  obtain ⟨a, rfl⟩ := exists_eq_one_tmul I x
  refine ⟨a, ?_⟩
  have h := DFunLike.congr_fun (closedFormsScalarEquiv_toLinearMap B.X.hom T U e) ((1 : T) ⊗ₜ[R] a)
  change closedFormsScalarEquiv B.X.hom T U e ((1 : T) ⊗ₜ[R] a) = _ at h
  rw [hx, scalarClosedFormsMap_tmul, one_smul] at h
  exact h.symm

variable (β : U.I₀ → U.I₀) (hβ : ∀ i, coverOpens U i ≤ ι[B.X].left ⁻¹ᵁ coverOpens U (β i))
  (hInv : Function.Involutive β)

include hI hβ hInv in
/-- The kernel of the actual quotient reduction on degree-one cohomology is the
submodule of multiples of the square-zero ideal. -/
theorem quotientPullbackH1_eq_zero_iff (z : H1 B.X.hom U) :
    scalarPullbackH1 B.X.hom T U z = 0 ↔ z ∈ I • (⊤ : Submodule R (H1 B.X.hom U)) := by
  let : IsLocalRing T := local_of_squareZero_quotient I hI
  let e := deRhamH1ScalarEquivOfInversionCover B U T β hβ hInv
  have h : e ((1 : T) ⊗ₜ[R] z) = scalarPullbackH1 B.X.hom T U z := by
    change scalarDeRhamH1Map B.X.hom T U ((1 : T) ⊗ₜ[R] z) = _
    rw [scalarDeRhamH1Map_tmul, one_smul]
  rw [← h, LinearEquiv.map_eq_zero_iff]
  exact one_tmul_eq_zero_iff I z

include hI hβ hInv in
/-- The inverse image of the quotient Hodge step is the original Hodge step
plus the multiples of the ideal, on an inversion-compatible affine cover. -/
theorem quotientPullbackH1_mem_hodge_iff (z : H1 B.X.hom U) :
    scalarPullbackH1 B.X.hom T U z ∈ hodgeF1 f' U' ↔
      z ∈ hodgeF1 B.X.hom U ⊔ I • (⊤ : Submodule R (H1 B.X.hom U)) := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := quotientPullClosedForms_surjective B U I b
    let y := closedFormClass B.X.hom U a
    have hh : scalarPullbackH1 B.X.hom T U (z - y) = 0 := by
      change scalarPullbackH1 B.X.hom T U (z - closedFormClass B.X.hom U a) = 0
      rw [map_sub, scalarPullbackH1_closedFormClass, ha, hb, sub_self]
    refine Submodule.mem_sup.mpr ⟨y, ⟨a, rfl⟩, z - y,
      (quotientPullbackH1_eq_zero_iff B U I hI β hβ hInv _).mp hh, ?_⟩
    rw [add_comm, sub_add_cancel]
  · intro hz
    obtain ⟨y, ⟨a, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add, (quotientPullbackH1_eq_zero_iff B U I hI β hβ hInv _).mpr hw,
      add_zero, scalarPullbackH1_closedFormClass]
    exact ⟨_, rfl⟩

end Langlands.AbelianScheme
