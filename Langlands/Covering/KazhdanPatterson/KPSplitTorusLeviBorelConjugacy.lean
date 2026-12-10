import Langlands.Covering.KazhdanPatterson.KPCoverBorelCoordinates
import Langlands.Global.AdelicIntertwiningStandardizationProof
import Langlands.GroupScheme.Dynamic.LieProof
import Langlands.GroupScheme.Rational.CentralRootRestriction
import Langlands.GroupScheme.Rational.StandardLeviLieWeights
import Langlands.GroupScheme.Rational.TorusSplitPart

/-! # Rational Borel conjugacy for a split torus Levi -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

/-- Every selected simple root of a parabolic presentation occurs in the Levi. A split
torus Levi therefore has an empty selected set. -/
theorem ParabolicRootPresentation.selected_eq_empty_of_isSplitTorus
    {k : Type u} [Field k] {A : CommGroupScheme (Spec (CommRingCat.of k))}
    {G P M : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M}
    (presentation : ParabolicRootPresentation p l a) (hM : IsSplitTorus M) :
    presentation.data.J = ∅ := by
  have := presentation.isCompatible.levi.isConnectedReductive.isAffineHom
  have := presentation.isCompatible.levi.isConnectedReductive.smooth
  have hrep := (presentation.isCompatible.levi.isClosedSubgroup.comp
    presentation.isCompatible.parabolic.isClosedSubgroup).isRepresentedBy_range
  rw [presentation.isCompatible.levi_eq] at hrep
  let iL := standardLeviTorusFactor presentation.data.i presentation.data.ν
    presentation.data.J hrep
  have hcentral : IsCentral iL := by
    obtain ⟨I, _, ⟨e⟩⟩ := hM
    have hc := isCentral_to_commGroupScheme
      (H := splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I) (iL ≫ e.hom)
    have h := hc.comp_iso e.symm
    change IsCentral ((iL ≫ e.hom) ≫ e.inv) at h
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro α hα
  have hroot : α ∈ relativeRoots iL :=
    selectedRoots_subset_relativeRoots_standardLeviTorusFactor dynamicLie
      presentation.data.i presentation.data.ν presentation.data.J hrep
      presentation.isCompatible.subset_simpleRoots hα
  apply (mem_relativeRoots.mp hroot).1
  have hz := root_restrict_eq_zero_of_isCentral iL (𝟙 presentation.data.T)
    presentation.isCompatible.maximalSplit.isSplitSubtorus.1
    (by
      change IsCentral ((𝟙 _) ≫ iL)
      rwa [Category.id_comp]) hroot
  simpa only [Category.id_comp] using hz

end Langlands.GroupScheme

namespace Langlands.KazhdanPatterson

open Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear

private local instance kpLinearScheme_locallyOfFiniteType (K : Type u) [Field K] (r : ℕ) :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

/-- Rational conjugation identifies a parabolic whose Levi is a split torus with the
standard Borel, compatibly with the Levi embeddings and the all-test radical images. -/
def KPSplitTorusLeviBorelConjugacyStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (r : ℕ)
    {Q M V : GroupScheme (Spec (CommRingCat.of K))}
    (q : Q ⟶ kpLinearScheme K r) (iV : V ⟶ Q) (l : M ⟶ Q),
    IsParabolicSubgroup q → LeviSubgroup.IsGeometricUnipotentRadical iV →
    IsRationalLeviSubgroup l → IsSplitTorus M →
    let F := family K r
    let B := kpBorelIndex K r
    ∃ (s : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ (kpLinearScheme K r).X)
      (eQ : F.P B ≅ Q) (κ : F.M B ≅ M),
      eQ.hom ≫ q ≫ ((kpLinearScheme K r).innerIso s).hom = F.p B ∧
      κ.hom ≫ l = F.l B ≫ eQ.hom ∧
      SubgroupFunctor.range (iV ≫ q ≫ ((kpLinearScheme K r).innerIso s).hom) =
        SubgroupFunctor.range (F.iU B ≫ F.p B)

theorem exists_kpBorelConjugate_of_isSplitTorus : KPSplitTorusLeviBorelConjugacyStatement.{u} := by
  intro K _ _ r Q M V q iV l hq hV hl hM
  dsimp only
  let F := family K r
  obtain ⟨I, s, eQ, κ, hq', hl', hV'⟩ := F.exists_standardConjugate q iV l hq hV hl
  have hI : I.val = ∅ :=
    (F.rootPresentation I).selected_eq_empty_of_isSplitTorus (IsSplitTorus.of_iso κ hM)
  have hIB : I = kpBorelIndex K r := Subtype.ext (hI.trans (kpBorelIndex_val K r).symm)
  subst I
  exact ⟨s, eQ, κ, hq', hl', hV'⟩

end Langlands.KazhdanPatterson
