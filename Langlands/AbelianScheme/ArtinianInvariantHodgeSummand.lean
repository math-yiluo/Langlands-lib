import Langlands.AbelianScheme.ArtinianDeRhamReductionNaturality
import Langlands.Algebra.QuotientInvariantIsotropicSummand
import Mathlib.RingTheory.LocalRing.Module

/-! # Lifting a Hodge summand with a compatible perfect pairing and action -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.Algebra Langlands.AlgebraicGeometry.AffineCechDeRham
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

namespace Langlands.AbelianScheme

private theorem exists_isCompl_hodge
    {S : Type u} [CommRing S] [IsArtinianRing S] [IsLocalRing S] [Algebra ℚ S]
    (A : AbelianScheme (Spec (CommRingCat.of S)))
    (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀] :
    ∃ N : Submodule S (H1 A.X.hom U), IsCompl (hodgeF1 A.X.hom U) N := by
  let π := toStructureH1 A.X.hom U
  let L := hodgeF1 A.X.hom U
  obtain ⟨_, hπ, _, _, _, hFree⟩ := artinianHodgeExact S A U
  let := hFree
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let p : Module.End S (H1 A.X.hom U) := 1 - s.comp π
  have hcomp (x : structureH1 A.X.hom U) : π (s x) = x := LinearMap.congr_fun hs x
  have hp : LinearMap.IsProj L p := by
    constructor
    · intro x
      change p x ∈ hodgeF1 A.X.hom U
      rw [← ker_toStructureH1]
      change π (x - s (π x)) = 0
      rw [map_sub, hcomp, sub_self]
    · intro x hx
      have hx' : π x = 0 := by
        change x ∈ hodgeF1 A.X.hom U at hx
        rw [← ker_toStructureH1] at hx
        exact hx
      change x - s (π x) = x
      rw [hx', map_zero, sub_zero]
  exact ⟨p.ker, hp.isCompl⟩

private theorem directSummand_finite_free
    {S Y : Type u} [CommRing S] [IsLocalRing S] [AddCommGroup Y] [Module S Y]
    [Module.Finite S Y] [Module.Free S Y]
    {L N : Submodule S Y} (hLN : IsCompl L N) : Module.Finite S L ∧ Module.Free S L := by
  let p := L.projectionOnto N hLN
  let h (x : L) : p (L.subtype x) = x := L.projectionOnto_apply_left hLN x
  let : Module.Finite S L := Module.Finite.of_surjective p (fun x => ⟨L.subtype x, h x⟩)
  let : Module.Projective S L := Module.Projective.of_split L.subtype p (LinearMap.ext h)
  exact ⟨inferInstance, Module.free_of_flat_of_isLocalRing⟩

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  (I : Ideal R) [IsLocalRing (R ⧸ I)] (hI : I * I = ⊥)
  (A : AbelianScheme (Spec (CommRingCat.of R)))
  (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
  (β : U.I₀ → U.I₀) (hβ : ∀ i, coverOpens U i ≤ ι[A.X].left ⁻¹ᵁ coverOpens U (β i))
  (hInv : Function.Involutive β)

local notation "T" => R ⧸ I
local notation "A₀" => quotientBaseChange I A
local notation "f₀" => scalarStructure A.X.hom T
local notation "U₀" => scalarAffineCover A.X.hom T U
local notation "H" => H1 A.X.hom U
local notation "H₀" => H1 f₀ U₀

variable {D : Type u} [Ring D] [Algebra ℚ D] [StarRing D] [FiniteDimensional ℚ D] [IsSimpleRing D]
  (r : D →ₐ[ℚ] (End0 (quotientBaseChange I A))ᵐᵒᵖ)

variable (P : H1 A.X.hom U ≃ₗ[R] Module.Dual R (H1 A.X.hom U))
  (P₀ : H1 (scalarStructure A.X.hom (R ⧸ I)) (scalarAffineCover A.X.hom (R ⧸ I) U) ≃ₗ[R ⧸ I]
    Module.Dual (R ⧸ I) (H1 (scalarStructure A.X.hom (R ⧸ I)) (scalarAffineCover A.X.hom (R ⧸ I) U)))
  (hP : ∀ x y, P x y = -P y x) (hP₀ : ∀ x y, P₀ x y = -P₀ y x)
  (hred : ∀ x y, P₀ (scalarPullbackH1 A.X.hom (R ⧸ I) U x) (scalarPullbackH1 A.X.hom (R ⧸ I) U y) =
    Ideal.Quotient.mk I (P x y))
  (hLag : ∀ y, y ∈ hodgeF1 (scalarStructure A.X.hom (R ⧸ I)) (scalarAffineCover A.X.hom (R ⧸ I) U) ↔
    ∀ x ∈ hodgeF1 (scalarStructure A.X.hom (R ⧸ I)) (scalarAffineCover A.X.hom (R ⧸ I) U), P₀ x y = 0)

include hP hP₀ hred hLag hβ hInv in
set_option maxHeartbeats 3100000 in
/-- A Rosati-compatible perfect pairing whose reduced Hodge step is
self-annihilating gives an invariant lifted Hodge summand for the corrected action. -/
theorem exists_artinianInvariantHodgeSummand
    (hAdj : ∀ a x y, P (deRhamRationalEnd (A := A) hI U (r a) x) y =
      P x (deRhamRationalEnd (A := A) hI U (r (star a)) y)) :
    ∃ L : Submodule R H, Module.Finite R L ∧ Module.Free R L ∧
      Module.Finite R (H ⧸ L) ∧ Module.Free R (H ⧸ L) ∧
      L ⊔ I • ⊤ = hodgeF1 A.X.hom U ⊔ I • ⊤ ∧
      (∀ a x, x ∈ L → deRhamRationalEnd (A := A) hI U (r a) x ∈ L) ∧
      (∀ y, y ∈ L ↔ ∀ x ∈ L, P x y = 0) := by
  let S := deRhamH1ScalarEquivOfInversionCover A U T β hβ hInv
  let L₀ := hodgeF1 f₀ U₀
  let ρ := (deRhamRationalEnd (A := A) hI U).comp r
  let : Module.Finite R H := (deRhamH1_finite_free_and_rank A U).1
  let : Module.Free R H := (deRhamH1_finite_free_and_rank A U).2.1
  have hq (x : H) : quotientModuleMap I S x = scalarPullbackH1 A.X.hom T U x := by
    change scalarDeRhamH1Map A.X.hom T U ((1 : T) ⊗ₜ[R] x) = _
    rw [scalarDeRhamH1Map_tmul, one_smul]
  have hStable (a : D) (x : H₀) (hx : x ∈ L₀) : quotientEndMap I S (ρ a) x ∈ L₀ := by
    obtain ⟨z, rfl⟩ := quotientModuleMap_surjective I S x
    rw [hq] at hx
    rw [quotientEndMap_apply, hq]
    apply (quotientPullbackH1_mem_hodge_iff A U I hI β hβ hInv _).mpr
    change deRhamRationalPullback hI U U (r a).unop.asHom z ∈ hodgeF1 A.X.hom U ⊔ I • ⊤
    apply deRhamRationalPullback_maps_hodge_sup hI U U β hβ hInv β hβ hInv
    exact (quotientPullbackH1_mem_hodge_iff A U I hI β hβ hInv z).mp hx
  obtain ⟨N₀, hN₀⟩ := exists_isCompl_hodge A₀ U₀
  obtain ⟨p, hp, hpRed, hpStar, hpComm⟩ := exists_invariant_isotropic_idempotent_lift I S P P₀ hP hP₀
    (fun x y => by rw [hq, hq, hred]) ρ hAdj hN₀ hLag hStable hI
  let L := p.range
  let N := p.ker
  have hLN : IsCompl L N := LinearMap.IsIdempotentElem.isCompl hp
  have hL := directSummand_finite_free hLN
  have hN := directSummand_finite_free hLN.symm
  let := hN.1
  let := hN.2
  let e := L.quotientEquivOfIsCompl N hLN
  refine ⟨L, hL.1, hL.2, Module.Finite.equiv e.symm, Module.Free.of_equiv e.symm, ?_, ?_, ?_⟩
  · ext x
    change x ∈ p.range ⊔ I • ⊤ ↔ x ∈ hodgeF1 A.X.hom U ⊔ I • ⊤
    rw [← quotientModuleMap_mem_range_iff I S p, hpRed, hq]
    exact quotientPullbackH1_mem_hodge_iff A U I hI β hβ hInv x
  · rintro a _ ⟨x, rfl⟩
    exact ⟨ρ a x, (DFunLike.congr_fun (hpComm a) x).symm⟩
  · exact mem_range_iff_annihilates_of_adjoint_complement P hP p hp hpStar

end Langlands.AbelianScheme
