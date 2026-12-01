import Langlands.AbelianScheme.ArtinianDeRhamPullback
import Langlands.AbelianScheme.ArtinianDeRhamSelfProductRank
import Langlands.AlgebraicGeometry.Modules.AffineQuasicoherentCohomologyVanishingProof

/-! # Vanishing of corrected de Rham pullback for zero homomorphisms -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open Langlands.Scheme Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.AlgebraicGeometry.Modules
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (unitModule)
open scoped CategoryTheory.MonObj

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 220000

namespace Langlands.AbelianScheme

private def trivialAbelian (S : Scheme.{u}) : AbelianScheme S where
  toGrp := 𝟙_ (GroupScheme S)
  comm := inferInstanceAs (IsCommMonObj (𝟙_ (Over S)))
  smooth := by
    change Smooth (𝟙 S)
    infer_instance
  proper := by
    change IsProper (𝟙 S)
    infer_instance
  geometricallyConnected := by
    change GeometricallyConnected (𝟙 S)
    constructor
    intro K _ x Y a b hp
    let : IsIso b := hp.isIso_snd_of_isIso
    exact b.homeomorph.connectedSpace_iff.mpr inferInstance

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]

private abbrev R₀ := Spec (CommRingCat.of R)
private abbrev Trivial := trivialAbelian (R₀ R)

private def trivialCover : Scheme.AffineOpenCover.{u} (Trivial R).X.left :=
  Scheme.AffineOpenCover.ofIsOpenCover (fun _ : PUnit.{u + 1} => ⊤)
    (TopologicalSpace.IsOpenCover.mk (by simp)) (fun _ => isAffineOpen_top (R₀ R))

private instance : Finite (trivialCover R).I₀ := inferInstanceAs (Finite PUnit.{u + 1})

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] in
private lemma trivialCotangentSubsingleton :
    Subsingleton Γ(GroupScheme.cotangentAtIdentity (Trivial R).toGrp, ⊤) := by
  let M := GroupScheme.cotangentAtIdentity (Trivial R).toGrp
  have h : IsZero M := GroupScheme.isZero_cotangentAtIdentity_tensorUnit (S := R₀ R)
  have e : (𝟙 M) = 0 := h.eq_of_src _ _
  refine ⟨fun x y => ?_⟩
  have eqZero (z : Γ(M, ⊤)) : z = 0 := congrArg (fun f : M ⟶ M => f.app ⊤ z) e
  exact (eqZero x).trans (eqZero y).symm

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] in
private lemma trivialStructureH1Subsingleton :
    Subsingleton (structureH1 (Trivial R).X.hom (trivialCover R)) := by
  let S := R₀ R
  let e := structureH1Equiv (Trivial R).X.hom (trivialCover R)
  have h := affineQuasicoherentCohomologyVanishing S (inferInstanceAs (IsAffine S))
    (unitModule S) (CechDegreeOne.isQuasicoherent_unit S) 0
  let :
      Subsingleton ((DerivedSections.relativeCohomology (Trivial R).X.hom 1).obj
        (unitModule (Trivial R).X.left)) :=
    ModuleCat.isZero_iff_subsingleton.mp (h.2 (CommRingCat.of R) (𝟙 S))
  exact e.injective.subsingleton

private lemma trivialDeRhamH1Subsingleton :
    Subsingleton (H1 (Trivial R).X.hom (trivialCover R)) := by
  obtain ⟨hf, hF, hr⟩ := deRhamH1_finite_free_and_rank (Trivial R) (trivialCover R)
  let := hf
  let := hF
  let := trivialCotangentSubsingleton R
  let := trivialStructureH1Subsingleton R
  let := structureH1_free_artinian (Trivial R) (trivialCover R)
  let : Nontrivial Γ(R₀ R, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  apply (Module.finrank_eq_zero_iff_of_free R _).mp
  rw [hr, finrank_closedForms_eq_cotangent,
    Module.finrank_eq_zero_of_subsingleton, Module.finrank_eq_zero_of_subsingleton, add_zero]

variable {R} {I : Ideal R} (hI : I * I = ⊥)
  {A B : AbelianScheme (R₀ R)}
  (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀] [Finite V.I₀]

/-- Corrected degree-one pullback sends the zero reduced homomorphism to zero. -/
theorem deRhamPullbackH1_zero :
    deRhamPullbackH1 hI U V (0 : quotientBaseChange I A ⟶ quotientBaseChange I B) = 0 := by
  let E := Trivial R
  let W := trivialCover R
  let := trivialDeRhamH1Subsingleton R
  have hz : (0 : quotientBaseChange I A ⟶ quotientBaseChange I E) ≫
      (0 : quotientBaseChange I E ⟶ quotientBaseChange I B) = 0 := zero_comp
  rw [← hz, deRhamPullbackH1_comp hI U W 0 V 0]
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, Subsingleton.elim (deRhamPullbackH1 hI W V 0 x) 0,
    map_zero, LinearMap.zero_apply]

end Langlands.AbelianScheme
