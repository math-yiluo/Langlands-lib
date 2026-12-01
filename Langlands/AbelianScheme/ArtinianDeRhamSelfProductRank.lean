import Langlands.AbelianScheme.ArtinianHodgeExact
import Langlands.AbelianScheme.CotangentSelfProduct
import Langlands.AbelianScheme.StructureCohomologyKunnethDimension
import Langlands.AlgebraicGeometry.Modules.SchemeIsoCohomology
import Langlands.AlgebraicGeometry.Picard.DualMapEqualityLocus
import Langlands.GroupScheme.HomScheme.GraphBaseChange

/-! # The rank of degree-one de Rham cohomology on the abelian self-product -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.Scheme Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.AlgebraicGeometry.Modules Langlands.AlgebraicGeometry.Modules.DerivedSections
open Langlands.AlgebraicGeometry.Picard.ElementaryArtinianIdealCohomology (structureCohomology)
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof (fibreMap)
open scoped CategoryTheory.MonObj

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 210000

namespace Langlands.AbelianScheme

section Artinian

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  (A : AbelianScheme (Spec (CommRingCat.of R))) (U : Scheme.AffineOpenCover.{u} A.X.left)
  (V : Scheme.AffineOpenCover.{u} (DualMapEquality.square A).X.left)
  [Finite U.I₀] [Finite V.I₀]

local notation "k" => IsLocalRing.ResidueField R
local notation "A₂" => DualMapEquality.square A

omit [Finite U.I₀] [Finite V.I₀] [IsArtinianRing R] in
private lemma finrank_closedForms_square :
    Module.finrank R (closedForms (A₂).X.hom V) =
      Module.finrank R (closedForms A.X.hom U) + Module.finrank R (closedForms A.X.hom U) := by
  let : Nontrivial Γ(Spec (CommRingCat.of R), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  obtain ⟨κ, hκ, ⟨E⟩⟩ := exists_finiteFreeCotangentAtIdentity A
  let := Fintype.ofFinite κ
  let ba := Langlands.Scheme.Modules.globalSectionBasis E ⊤
  let := Module.Finite.of_basis ba
  let := Module.Free.of_basis ba
  rw [finrank_closedForms_eq_cotangent, finrank_closedForms_eq_cotangent,
    (cotangentSelfProductEquiv A).finrank_eq, Module.finrank_prod]

open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (unitModule)

private def structureCohomologyOverIso {K : Type u} [Field K]
    {X Y : Over (Spec (CommRingCat.of K))} (e : X ≅ Y) (n : ℕ) :
    structureCohomology X n ≅ structureCohomology Y n := by
  let F := (Over.forget _).mapIso e
  have h : F.hom ≫ Y.hom = X.hom := Over.w e.hom
  change (relativeCohomology X.hom n).obj (unitModule X.left) ≅
    (relativeCohomology Y.hom n).obj (unitModule Y.left)
  rw [← h]
  exact (relativeCohomology (F.hom ≫ Y.hom) n).mapIso
    (Langlands.Scheme.Modules.pullbackUnitIso F.hom).symm ≪≫
      relativeCohomologyPullbackIso F Y.hom (unitModule Y.left) n

private lemma finrank_structureH1_square :
    Module.finrank R (structureH1 (A₂).X.hom V) =
      Module.finrank R (structureH1 A.X.hom U) + Module.finrank R (structureH1 A.X.hom U) := by
  let t := fibreMap (R := CommRingCat.of R) k
  let A₀ := (baseChange t).obj A
  let B₀ := (baseChange t).obj A₂
  let U₀ := fibreAffineCover A.X.hom k U
  let V₀ := fibreAffineCover (A₂).X.hom k V
  let E := (structureH1ResidueEquiv A U U₀).trans (structureH1Equiv A₀.X.hom U₀)
  let F := (structureH1ResidueEquiv A₂ V V₀).trans (structureH1Equiv B₀.X.hom V₀)
  let : Module.Free R (structureH1 (A₂).X.hom V) := structureH1_free_artinian A₂ V
  let : Module.Free R (structureH1 A.X.hom U) := structureH1_free_artinian A U
  have eA : Module.finrank R (structureH1 A.X.hom U) = Module.finrank k (structureCohomology A₀.X 1) :=
    Module.finrank_baseChange.symm.trans E.finrank_eq
  have eB : Module.finrank R (structureH1 (A₂).X.hom V) = Module.finrank k (structureCohomology B₀.X 1) :=
    Module.finrank_baseChange.symm.trans F.finrank_eq
  let e : B₀.X ≅ A₀.X ⨯ A₀.X :=
    (Grp.forget _).mapIso (GroupScheme.baseChangeTensorIso t A.toGrp A.toGrp) ≪≫
      (tensorLeftIsoProd A₀.X).app A₀.X
  have eProd :=
    (structureCohomologyOverIso e 1).toLinearEquiv.finrank_eq
  have geometry := Langlands.AlgebraicGeometry.Picard.product_geometry A₀.X A₀.X
  let := geometry.1
  let := geometry.2.1
  rw [eA, eB, eProd, finrank_structureCohomology_prod A₀.X A₀.X 1,
    ← (antidiagonalEquiv 1).sum_comp, Fin.sum_univ_two]
  change Module.finrank k (structureCohomology A₀.X 0) *
      Module.finrank k (structureCohomology A₀.X 1) +
    Module.finrank k (structureCohomology A₀.X 1) *
      Module.finrank k (structureCohomology A₀.X 0) = _
  rw [finrank_structureCohomology_zero A₀.X, one_mul, mul_one]

omit [Finite V.I₀] in
/-- The Hodge sequence splits over the Artinian local base, by freeness
of the function cohomology. -/
theorem deRhamH1_finite_free_and_rank :
    Module.Finite R (H1 A.X.hom U) ∧ Module.Free R (H1 A.X.hom U) ∧
      Module.finrank R (H1 A.X.hom U) =
        Module.finrank R (closedForms A.X.hom U) + Module.finrank R (structureH1 A.X.hom U) := by
  obtain ⟨hi, hp, hCF, hCr, hOF, hOr⟩ := artinianHodgeExact R A U
  let := hCF
  let := hCr
  let := hOF
  let := hOr
  let h : Function.Exact (closedFormClass A.X.hom U) (toStructureH1 A.X.hom U) := by
    rw [LinearMap.exact_iff, ker_toStructureH1]
    rfl
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (toStructureH1 A.X.hom U) LinearMap.id hp
  let e := (h.splitSurjectiveEquiv hi ⟨s, hs⟩).val
  exact ⟨Module.Finite.equiv e.symm, Module.Free.of_equiv e.symm,
    e.finrank_eq.trans Module.finrank_prod⟩

/-- Degree-one de Rham cohomology has twice the rank on the abelian
self-product, for any two finite affine covers. -/
theorem finrank_deRhamH1_square :
    Module.finrank R (H1 (A₂).X.hom V) =
      Module.finrank R (H1 A.X.hom U) + Module.finrank R (H1 A.X.hom U) := by
  rw [(deRhamH1_finite_free_and_rank A₂ V).2.2,
    (deRhamH1_finite_free_and_rank A U).2.2, finrank_closedForms_square A U V,
    finrank_structureH1_square A U V]
  abel

end Artinian

end Langlands.AbelianScheme
