import Langlands.Covering.CentralCoverCompetingBruhatTest
import Langlands.Covering.CentralCoverNestedSplitSections
import Langlands.Covering.CentralCoverParabolicCuspidalSeparation
import Langlands.Global.AdelicStandardRootFunctional
import Langlands.GroupScheme.Rational.SplitTorusCharacterRestriction
import Langlands.Representation.Exponents.MaximalLeviExponentTransport

/-! # Cuspidal pairings of convergent Eisenstein series induced from a split torus -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Set TensorProduct
open scoped Classical CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
  Langlands.Global.AdelicGroupPoints
open Langlands.Aubert.General.RationalPointFamily (SimpleRoot)
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν

omit [NumberField F] in
private theorem chamberEmbedding_eq_torusRestrictReal (J : Idx)
    (x : RealCharacterParameter F (fam.P J)) :
    fam.chamberEmbedding J x = fam.torusRestrictReal J x := by
  induction x using TensorProduct.inductionOn with
  | tmul a χ => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

omit [NumberField F] in
private theorem empty_of_chamberEmbedding_surjective (J : Idx)
    (h : Function.Surjective (fam.chamberEmbedding J)) : J.val = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro α hα
  let β : relativeRoots fam.i := ⟨α, simpleRelativeRoots_subset_relativeRoots fam.i fam.ν (J.2 hα)⟩
  obtain ⟨x, hx⟩ := h ((1 : ℝ) ⊗ₜ[ℤ] α)
  have hann := fam.torusRestrictReal_mem_corootAnnihilator J x
  rw [← chamberEmbedding_eq_torusRestrictReal fam J x, hx] at hann
  have hz := (mem_corootAnnihilator fam.i fam.coroots J.val _).mp hann β hα
  change pair fam.T ((1 : ℝ) ⊗ₜ[ℤ] β.val) (fam.coroots.realCoroot β) = 0 at hz
  rw [fam.coroots.pair_root_realCoroot β] at hz
  norm_num at hz

omit [NumberField F] in
private theorem chamberEmbedding_surjective_of_split (I : Idx) (hM : IsSplitTorus (fam.M I)) :
    Function.Surjective (fam.chamberEmbedding I) := by
  have : Mono (fam.torus I).hom.hom.left := by
    have he := congrArg (fun f : fam.T.toGrp ⟶ G => f.hom.hom.left) (fam.torus_comp I)
    change (fam.torus I).hom.hom.left ≫ (fam.l I).hom.hom.left ≫ (fam.p I).hom.hom.left = _ at he
    exact mono_of_mono_fac he
  intro x
  obtain ⟨y, hy⟩ := fam.maximalSplit.isSplitSubtorus.1.rationalCharacterRestrictReal_surjective_of_mono
    hM (fam.torus I) x
  obtain ⟨z, hz⟩ := LinearMap.baseChange_surjective ℝ
    (g := (characterRestrict (fam.l I)).toIntLinearMap)
    (fam.isCompatible I).levi.characterRestrict_bijective.surjective y
  refine ⟨z, ?_⟩
  calc
    fam.chamberEmbedding I z = rationalCharacterRestrictReal (fam.torus I ≫ fam.l I) z :=
      chamberEmbedding_eq_torusRestrictReal fam I z
    _ = rationalCharacterRestrictReal (fam.torus I) (rationalCharacterRestrictReal (fam.l I) z) :=
      (rationalCharacterRestrictReal_comp_apply (fam.torus I) (fam.l I) z).symm
    _ = x := (congrArg (rationalCharacterRestrictReal (fam.torus I)) hz).trans hy

omit [NumberField F] in
/-- The standard parabolic with a split torus Levi is the minimal standard parabolic. -/
theorem standardIndex_eq_empty_of_splitLevi (I : Idx) (hM : IsSplitTorus (fam.M I)) : I.val = ∅ :=
  empty_of_chamberEmbedding_surjective fam I (chamberEmbedding_surjective_of_split fam I hM)

omit [NumberField F] in
private theorem realPart_surjective (P : GroupScheme (Spec (CommRingCat.of F))) :
    Function.Surjective (parameterRealPart F P) := by
  let f : RealCharacterParameter F P →ₗ[ℝ] ComplexCharacterParameter F P :=
    AlgebraTensorModule.map Complex.ofRealCLM.toLinearMap LinearMap.id
  have hf : (parameterRealPart F P).comp f = LinearMap.id := by
    apply AlgebraTensorModule.ext
    intro s χ
    change (s : ℂ).re ⊗ₜ[ℤ] χ = s ⊗ₜ[ℤ] χ
    rw [Complex.ofReal_re]
  exact fun y => ⟨f y, LinearMap.congr_fun hf y⟩

variable [Mono fam.i.hom.hom.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (lifts : CoverStandardRadicalLifts fam π σ) [Fintype (relativeWeylGroup fam.i)]
  (I J : StandardIndex F G fam.i fam.ν)
  [Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p I) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU

set_option quotPrecheck false in
local notation "hA" => (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
set_option quotPrecheck false in
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1
local notation "Ki" => K.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G))

set_option maxHeartbeats 2400000 in
/-- For a split torus source, every other standard constant term of a convergent
Eisenstein series vanishes under the intrinsic cuspidal pairings. -/
def CoverTorusRegularCuspidalVanishingStatement : Prop :=
  have := ‹Mono fam.i.hom.hom.left›
  have := ‹Fintype (relativeWeylGroup fam.i)›
  have := ‹Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left›
  have := hN
  have := hrho
  IsSplitTorus (fam.M I) → J ≠ I → IsMaximalCompactSubgroup F G K →
  ∀ φ : E → ℂ,
    IsCoverAutomorphicFunctionOn hsmooth hcalc π
      (parabolicCoverSubgroup σ (fam.iU I) (fam.l I) (lifts.representedRadicalLift I)) Ki rho φ →
    ∃ R : ℝ, ∀ lam, (fam.rootPresentation I).IsRegularParameter hA hT R lam →
      InCoverCuspidalAnnihilator hπ hσ fam rho J
        (lifts.constantTerm J (eisensteinSeries hK π σ φ lam))

set_option maxHeartbeats 2400000 in
theorem coverTorusRegularCuspidalVanishing :
    CoverTorusRegularCuspidalVanishingStatement fam hπ hσ lifts I J hK rho hN hrho hsmooth hcalc := by
  intro hM hJI hKmax φ hφ
  have hI := standardIndex_eq_empty_of_splitLevi fam I hM
  have hle (S : Idx) : I ≤ S := by
    change I.val ⊆ S.val
    rw [hI]
    exact empty_subset _
  have hnot : ¬ J ≤ I := fun h => hJI (le_antisymm h (hle J))
  have hmin : fam.indexOfSimpleRoots ∅ = I := by
    apply Subtype.ext
    rw [hI]
    ext α
    change (∃ β ∈ (∅ : Finset (SimpleRoot fam.i fam.ν)), β.val = α) ↔ α ∈ (∅ : Set _)
    simp
  have hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K := hmin.symm ▸ hK
  obtain ⟨s⟩ := nonempty_coverPositiveSplitSection fam hπ (π := π) J
  obtain ⟨R, data, m, htest⟩ := coverCompetingBruhatTest hπ hσ hK
    (lifts.isLift_representedRadicalLift I) (lifts.isLift_representedRadicalLift J)
    s.base s.lift rho hsmooth hcalc hKmin hN hrho hKmax s.mem s.log s.projects φ hφ
  have hEmpty : IsEmpty (Fin data.size) := ⟨fun k => by
    have hsurj : Function.Surjective (fam.chamberEmbedding J) := by
      intro y
      let w := relativeWeylRealCharacterAction fam.i (data.weyl k)
      obtain ⟨x, hx⟩ := chamberEmbedding_surjective_of_split fam I hM (w.symm y)
      obtain ⟨lam, hlam⟩ := realPart_surjective (fam.P I) x
      refine ⟨parameterRealPart F (fam.P J) (data.linear k lam), ?_⟩
      rw [data.ambient k lam, hlam, hx]
      exact w.apply_symm_apply y
    exact hJI (Subtype.ext ((empty_of_chamberEmbedding_surjective fam J hsurj).trans hI.symm))⟩
  refine ⟨R, fun lam hlam H hH ψ hψ hcus t => ?_⟩
  have h := congrFun ((htest lam hlam H hH ψ hψ hcus).2 0) t
  rw [← lifts.coverSubgroupConstantTerm_representedRadicalLift]
  have hpol : coverCompetingTestPolynomial data m lam 0 = 1 := Finset.prod_of_isEmpty _
  simp only [hpol, map_one, Module.End.one_apply, coverNestedTestInput, ite_eq_right hnot] at h
  have hz : coverLeviTestPairing fam J hπ hσ ψ 0 t = 0 := by
    simp [coverLeviTestPairing]
  rw [Pi.sub_apply, hz, sub_zero] at h
  exact h

end Langlands.Covering.CentralCover
