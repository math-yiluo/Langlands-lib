import Langlands.Global.AdelicEqualLeviBruhatPieces
import Langlands.Global.AdelicFullSourceBruhatCellIdentity
import Langlands.Global.AdelicFullSourceBruhatSummandEisenstein
import Langlands.Global.AdelicEisensteinConstantTermPartsReduction
import Langlands.Global.AdelicBruhatFibreCombinatorics
import Langlands.Global.AdelicIntrinsicRelativeEisenstein

/-! # The identity Bruhat cell of nested standard parabolics -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Group.RelativeWeylIndexing Langlands.Aubert.General.RationalPointFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I Q : StandardIndex F G fam.i fam.ν}
  (b : fam.StandardBruhatConstantTermData I Q) (hIQ : I ≤ Q)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Param" => ComplexCharacterParameter F (fam.P I)
local notation "Points" => AdelicGroupPoints F G
local notation "Γ" => parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)

attribute [local instance] isClosedImmersion_p closedU

/-- The identity Weyl element is minimal for every pair of standard parabolics. -/
abbrev identityWeylIndex : b.Index := ⟨1, isMinimal_one b.system _ _⟩

omit [NumberField F] in
include hIQ in
/-- For nested parabolics, the identity cell has the whole inducing parabolic as source. -/
theorem sourceIndex_identity : b.sourceIndex b.identityWeylIndex = I := by
  apply (b.sourceIndex_eq_iff _).mpr
  intro α hα
  change schemeWeylCharacterAction fam.i 1 α ∈ Q.val
  rw [map_one]
  exact hIQ hα

omit [NumberField F] in
include hIQ in
private theorem simpleRootsOfIndex_subset : fam.simpleRootsOfIndex I ⊆ fam.simpleRootsOfIndex Q :=
  fun α hα => (fam.mem_simpleRootsOfIndex_iff_val α).mpr
    (hIQ ((fam.mem_simpleRootsOfIndex_iff_val α).mp hα))

omit [NumberField F] in
include hIQ in
/-- The intersection on the target side of the identity cell is the inducing parabolic. -/
theorem targetIndex_identity : b.targetIndex b.identityWeylIndex = I := by
  let : Fintype (SimpleRoot fam.i fam.ν) :=
    (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).fintype
  change fam.indexOfSimpleRoots (intersectionSubset b.system (fam.simpleRootsOfIndex I)
    (fam.simpleRootsOfIndex Q) (1 : relativeWeylGroup fam.i)⁻¹) = I
  rw [inv_one]
  refine (congrArg fam.indexOfSimpleRoots ?_).trans (fam.indexOfSimpleRoots_simpleRootsOfIndex I)
  ext α
  simp only [intersectionSubset, Finset.mem_filter, one_mul, inv_one, mul_one]
  exact ⟨fun h => mem_of_simple_mem_standardSubgroup b.system h.2,
    fun h => ⟨simpleRootsOfIndex_subset hIQ h, simple_mem_standardSubgroup _ h⟩⟩

omit [NumberField F] in
include hIQ in
/-- A Weyl element in the identity fibre sends the inducing simple roots into the root
lattice of the outer Levi. -/
theorem weyl_mem_outerRootLattice_of_mem_identityFibre {w : relativeWeylGroup fam.i}
    (hw : w ∈ doubleCoset b.system (fam.simpleRootsOfIndex Q) (fam.simpleRootsOfIndex I) 1)
    {α : characterLattice fam.T} (hα : α ∈ I.val) :
    schemeWeylCharacterAction fam.i w α ∈ AddSubgroup.closure Q.val := by
  obtain ⟨a, ha, c, hc, rfl⟩ := hw
  rw [mul_one]
  have hsub : rootSet fam.i fam.ν (fam.simpleRootsOfIndex Q) ⊆ AddSubgroup.closure Q.val := by
    rw [fam.rootSet_simpleRootsOfIndex_eq Q]
    exact AddSubgroup.subset_closure
  exact weyl_mem_of_mem_standardSubgroup b.realizes _ hsub ((standardSubgroup b.system _).mul_mem ha
      (standardSubgroup_mono b.system (simpleRootsOfIndex_subset hIQ) hc))
    (AddSubgroup.subset_closure (hIQ hα))

set_option maxHeartbeats 2400000 in
include hIQ in
/-- For the identity rational lift, the identity term at `Q` is the relative Eisenstein
series of the original inducing form. -/
theorem identitySummand_eq_relativeSeries {K : Subgroup Points}
    (hK : ∀ L : Idx, IsIwasawaCompact (fam.p L) K)
    (t : NestedLeviParabolic fam I Q) {φ : Points → ℂ}
    (hφ : IsLeftInvariantUnder F G Γ φ) (lam : Param) :
    b.withIdentityLift.summand (hK (fam.indexOfSimpleRoots ∅))
      b.withIdentityLift.identityWeylIndex φ lam =
        t.relativeEisensteinSeries ((hK I).parameterTwist φ lam) := by
  let b₁ := b.withIdentityLift
  let w : b₁.FullSourceIndex := ⟨b₁.identityWeylIndex, b₁.sourceIndex_identity hIQ⟩
  obtain ⟨c, π, hπ, hConj, hVal⟩ := b₁.fullSourceIntertwiningValue_eq_twist hK w φ hφ
  have hLift : (b₁.lift w.val).val = 1 :=
    congrArg Subtype.val (b.withIdentityLift_lift_of_eq_one w.val rfl)
  have hIntertwining {L : Idx} (hL : L = I) (c : fam.M L ⟶ fam.M I)
      (π : fam.P L ⟶ fam.M L) (hπ : fam.l L ≫ π = 𝟙 (fam.M L))
      (hc : IsWeylConjugation (fam.p I) (fam.l I) (fam.p L) (fam.l L) (b₁.lift w.val).val c) :
      (hK L).parameterTwist
        ((hK I).intertwiningOperator (hK L) (fam.iU I) (fam.l I) (fam.iU L) c π
          (b₁.lift w.val).val φ lam) (weylParameter (fam.l I) c π lam) =
        (hK I).parameterTwist φ lam := by
    subst L
    have hc' : c = 𝟙 (fam.M I) := by
      apply ((fam.isCompatible I).levi.isClosedSubgroup.isRepresentedBy_range).hom_ext
      apply ((fam.isCompatible I).parabolic.isClosedSubgroup.isRepresentedBy_range).hom_ext
      have h := hc.comp_eq
      rw [hLift, ← G.innerIso_inv_hom, inv_one, G.innerIso_one_hom, Category.comp_id] at h
      simpa only [Category.assoc, Category.id_comp] using h
    rw [hLift, hc', weylParameter_one_self (fam.rootPresentation I) π hπ, LinearMap.id_apply]
    congr 1
    funext g
    exact (hK I).intertwiningOperator_one_self (fam.iU I) (fam.rootPresentation I) π hπ
      (fam.isUnipotentRadical I) φ (fun x hx => hφ x (Subgroup.mem_sup_left hx)) lam g
  change b₁.summand _ w.val φ lam = _
  rw [b₁.summand_eq_relativeEisensteinSeries, (hVal lam).2,
    hIntertwining (b₁.targetIndex_identity hIQ) c π hπ hConj]
  have hRelative {L : Idx} (hL : L = I) (t' : NestedLeviParabolic fam L Q) :
      t'.relativeEisensteinSeries ((hK I).parameterTwist φ lam) =
        t.relativeEisensteinSeries ((hK I).parameterTwist φ lam) := by
    subst L
    exact (EisensteinConstantTermPartsReduction.relativeSeries_congr t' t _).2
  exact hRelative (b₁.targetIndex_identity hIQ) (b₁.piece w.val).target

attribute [local instance] relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit
  relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot

private local instance (L : Idx) : Mono (CommGroupScheme.groupHom (fam.f L)).hom.hom.left :=
  (fam.rootPresentation L).mono_groupHom_f

include b in
/-- Sufficient regularity in the ambient chamber implies any prescribed intrinsic
regularity for the parameter of the same inducing parabolic in the outer Levi. -/
theorem exists_intrinsicRegular_of_ambientRegular [Fintype (relativeWeylGroup fam.i)]
    (R : ℝ) :
    ∃ B : ℝ, ∀ lam : Param,
      (fam.rootPresentation I).IsRegularParameter (fam.isCompatible I).splitComponent.1.1.1
        fam.maximalSplit.isSplitSubtorus.1 B lam →
      (NestedLeviParabolic.intrinsicRootPresentation (fam := fam) hIQ).IsRegularParameter
        ((fam.intrinsicStandardFamily Q).isCompatible
          (fam.intrinsicStandardIndex Q I hIQ)).splitComponent.1.1.1
        fam.maximalSplit.isSplitSubtorus.1 R (fam.intrinsicNestedParameterEquiv hIQ lam) := by
  obtain ⟨_, _, π, _, _, hπ, _⟩ := (fam.isCompatible I).levi.exists_unipotentRadical_retraction
  have hW := weylParameter_one_self (fam.rootPresentation I) π hπ
  have hch (lam : Param) : fam.chamberEmbedding I (parameterRealPart F (fam.P I)
      (weylParameter (fam.l I) (𝟙 (fam.M I)) π lam)) =
        relativeWeylRealCharacterAction fam.i b.identityWeylIndex.val
          (fam.chamberEmbedding I (parameterRealPart F (fam.P I) lam)) := by
    change _ = relativeWeylRealCharacterAction fam.i 1 _
    rw [hW, LinearMap.id_apply, map_one]
    rfl
  obtain ⟨B, hB⟩ := b.exists_intrinsicRegular_weylParameter b.identityWeylIndex
    (b.targetIndex_identity hIQ) hIQ hch R
  exact ⟨B, fun lam hlam => by simpa only [hW, LinearMap.id_apply] using hB lam hlam⟩

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData
