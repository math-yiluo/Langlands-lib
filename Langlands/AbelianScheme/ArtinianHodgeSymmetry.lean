import Langlands.AbelianScheme.ArtinianDeRhamSelfProductRank
import Langlands.AbelianScheme.FieldStructureSheafH1DimensionProof
import Langlands.AbelianScheme.InvariantRelativeDifferentials
import Langlands.AlgebraicGeometry.SmoothConnectedRelativeDimensionProof
import Langlands.AlgebraicGeometry.SmoothDifferentialsFiniteLocalBasisRank
import Langlands.AlgebraicGeometry.PullbackFiniteLocalBasisRankProof
import Langlands.AlgebraicGeometry.FreeSectionPullback

/-! # Equal ranks of the two Hodge terms over an Artinian local rational base -/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits hiding pullback
open Langlands.Scheme AlgebraicGeometry.Scheme.Modules
open Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.AlgebraicGeometry.Picard.ElementaryArtinianIdealCohomology (structureCohomology)
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof (fibreMap)
open scoped CategoryTheory.MonObj

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] [IsLocalRing R]

set_option maxHeartbeats 1000000 in
/-- Over a local spectrum, a module sheaf with a locally free family of local
generators is free on the generators of a chart containing the closed point. -/
theorem exists_free_iso_of_isLocallyFreeData {M : (Spec (CommRingCat.of R)).Modules}
    (q : SheafOfModules.LocalGeneratorsData.{u} M) (hq : q.IsLocallyFreeData) :
    ∃ i, Nonempty (SheafOfModules.free (R := (Spec (CommRingCat.of R)).ringCatSheaf)
      (q.generators i).I ≅ M) := by
  let T := Spec (CommRingCat.of R)
  have hclosed : IsLocalRing.closedPoint R ∈ ⨆ i, q.X i :=
    (_root_.Opens.coversTop_iff T q.X).mp q.coversTop ▸
      (show IsLocalRing.closedPoint R ∈ (⊤ : T.Opens) from trivial)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hclosed
  refine ⟨i, ?_⟩
  let κ := (q.generators i).I
  have htop : q.X i = ⊤ := by
    apply top_unique
    intro x _
    exact (IsLocalRing.specializes_closedPoint x).mem_open (q.X i).isOpen hi
  let : IsIso (q.generators i).π := hq.isIso i
  have H : Nonempty (SheafOfModules.free (R := T.ringCatSheaf.over (⊤ : T.Opens)) κ ≅
      M.over (⊤ : T.Opens)) := by
    have H₀ : Nonempty (SheafOfModules.free (R := T.ringCatSheaf.over (q.X i)) κ ≅
        M.over (q.X i)) := ⟨asIso (q.generators i).π⟩
    exact htop ▸ H₀
  obtain ⟨e⟩ := H
  let W : T.Opens := ⊤
  let pres : PreservesColimitsOfShape (Discrete κ) (Scheme.Modules.overEquiv W).functor :=
    (Scheme.Modules.overEquiv W).toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape
  let e₁ : SheafOfModules.free (R := W.toScheme.ringCatSheaf) κ ≅ M.restrict W.ι :=
    @SheafOfModules.mapFreeIso _ _ _ _ _ _ _ _ _ _ _ _ (Scheme.Modules.overEquiv W).functor κ pres
      (W.sheafOfModulesEquivOverUnit T.ringCatSheaf).symm ≪≫
      (Scheme.Modules.overEquiv W).functor.mapIso e ≪≫ (Scheme.Modules.overFunctorEquiv W).app M
  let j := T.topIso.inv
  let : (SheafOfModules.pushforward j.toRingCatSheafHom).IsRightAdjoint :=
    (pullbackPushforwardAdjunction j).isRightAdjoint
  exact ⟨(SheafOfModules.pullbackObjFreeIso j.toRingCatSheafHom κ).symm ≪≫
      (pullback j).mapIso (e₁ ≪≫ (Scheme.Modules.restrictFunctorIsoPullback W.ι).app M) ≪≫
      (pullbackComp j W.ι).app M ≪≫ (pullbackCongr (Scheme.toIso_inv_ι T)).app M ≪≫
      (pullbackId T).app M⟩

/-- An abelian scheme over an Artinian local base has a relative dimension. -/
theorem exists_hasRelativeDimension_artinian [IsArtinianRing R]
    (A : AbelianScheme (Spec (CommRingCat.of R))) : ∃ g : ℕ, A.HasRelativeDimension g := by
  have : Ring.KrullDimLE 0 R := Ring.KrullDimLE.mk₀ fun I _ => IsArtinianRing.isMaximal_of_isPrime I
  have : Subsingleton (Spec (CommRingCat.of R)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum R))
  have : Nonempty (Spec (CommRingCat.of R)) := ⟨IsLocalRing.closedPoint R⟩
  have : ConnectedSpace A.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := A.X.hom)
  exact Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _ A.X.hom
    inferInstance inferInstance

/-- Over a local rational base, compatible closed one-forms have rank equal to the
relative dimension. -/
theorem finrank_closedForms_eq_of_hasRelativeDimension [Algebra ℚ R]
    (A : AbelianScheme (Spec (CommRingCat.of R))) (U : Scheme.AffineOpenCover.{u} A.X.left)
    (g : ℕ) (hg : A.HasRelativeDimension g) :
    Module.finrank R (closedForms A.X.hom U) = g := by
  have hΩ := Langlands.Scheme.smoothDifferentialsFiniteLocalBasisRank A.X.left _ A.X.hom
  have hC := Langlands.Scheme.Modules.pullbackFiniteLocalBasisRank _ A.X.left
    (Langlands.GroupScheme.identitySection A.toGrp) (Langlands.Scheme.relativeDifferentials A.X.hom)
  obtain ⟨q, hq, hrk⟩ := hC.2 g (hΩ.2 g hg)
  obtain ⟨i, ⟨e⟩⟩ := exists_free_iso_of_isLocallyFreeData q hq
  obtain ⟨c⟩ := hrk i
  have : Fintype (q.generators i).I := Fintype.ofEquiv _ c.symm
  have : Nontrivial Γ(Spec (CommRingCat.of R), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  have h₁ := finrank_closedForms_eq_cotangent A U
  have h₂ := Module.finrank_eq_card_basis (Langlands.Scheme.Modules.globalSectionBasis e ⊤)
  exact h₁.trans (h₂.trans ((Fintype.card_congr c).trans (Fintype.card_fin g)))

/-- Over an Artinian local rational base, the degree-one function cohomology has
rank equal to the relative dimension. -/
theorem finrank_structureH1_eq_of_hasRelativeDimension [IsArtinianRing R] [Algebra ℚ R]
    (A : AbelianScheme (Spec (CommRingCat.of R))) (U : Scheme.AffineOpenCover.{u} A.X.left)
    [Finite U.I₀] (g : ℕ) (hg : A.HasRelativeDimension g) :
    Module.finrank R (structureH1 A.X.hom U) = g := by
  let k := IsLocalRing.ResidueField R
  let t := fibreMap (R := CommRingCat.of R) k
  let A₀ := (baseChange t).obj A
  let U₀ := fibreAffineCover A.X.hom k U
  let E := (structureH1ResidueEquiv A U U₀).trans (structureH1Equiv A₀.X.hom U₀)
  have : Module.Free R (structureH1 A.X.hom U) := structureH1_free_artinian A U
  have eA : Module.finrank R (structureH1 A.X.hom U) =
      Module.finrank k (structureCohomology A₀.X 1) :=
    Module.finrank_baseChange.symm.trans E.finrank_eq
  have hg₀ : A₀.HasRelativeDimension g := hasRelativeDimension_baseChange A g hg t
  exact eA.trans (fieldStructureSheafH1Dimension k A₀ g hg₀).2

/-- **Hodge symmetry of ranks.** Over an Artinian local rational base, the
compatible closed one-forms and the degree-one function cohomology have the same
rank on every finite affine cover. -/
theorem finrank_closedForms_eq_finrank_structureH1 [IsArtinianRing R] [Algebra ℚ R]
    (A : AbelianScheme (Spec (CommRingCat.of R))) (U : Scheme.AffineOpenCover.{u} A.X.left)
    [Finite U.I₀] :
    Module.finrank R (closedForms A.X.hom U) = Module.finrank R (structureH1 A.X.hom U) := by
  obtain ⟨g, hg⟩ := exists_hasRelativeDimension_artinian A
  exact (finrank_closedForms_eq_of_hasRelativeDimension A U g hg).trans
    (finrank_structureH1_eq_of_hasRelativeDimension A U g hg).symm

/-- Over an Artinian local rational base, degree-one de Rham cohomology has twice
the rank of its function quotient. -/
theorem finrank_H1_eq_two_mul_structureH1 [IsArtinianRing R] [Algebra ℚ R]
    (A : AbelianScheme (Spec (CommRingCat.of R))) (U : Scheme.AffineOpenCover.{u} A.X.left)
    [Finite U.I₀] :
    Module.finrank R (H1 A.X.hom U) = 2 * Module.finrank R (structureH1 A.X.hom U) := by
  rw [(deRhamH1_finite_free_and_rank A U).2.2, finrank_closedForms_eq_finrank_structureH1, two_mul]

end Langlands.AbelianScheme
