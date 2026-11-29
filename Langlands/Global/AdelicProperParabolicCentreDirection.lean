import Langlands.Automorphic.GroupSchemeCentralCurveAction
import Langlands.Global.AdelicHalfModulusRootProductProof
import Langlands.Global.AdelicInducedInnerProductGramCoordinateProof
import Langlands.Global.AdelicParameterCharacterDifferential
import Langlands.Global.AdelicRelativeAmbientParameterProduct
import Langlands.Global.AdelicSplitCentreTangentDecomposition
import Langlands.Global.AdelicSplitCentreUnitaryCharacter
import Langlands.GroupScheme.SimplyConnected.CoverPreimageCentralProduct

/-! # A central Levi operator with nonzero shift on relative parameters -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre
  Langlands.Algebra.EnvelopingCharacterShift

namespace StandardParabolicFamily

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

private theorem adjointDeterminant_relative (P : StandardIndex F G fam.i fam.ν)
    [IsClosedImmersion (fam.p P).hom.hom.left] :
    ((1 : ℝ) ⊗ₜ[ℤ] Lie.adjointDeterminantCharacter (fam.P P)) ∈
      relativeParameterSpace (F := F) (fam.p P) := by
  let r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P) :=
    ⟨⟨fam.T, fam.i, fam.ν, P.val, fam.f P⟩, fam.isCompatible P⟩
  let j := splitCentreParabolicLift r
  have hj : j ≫ fam.p P = canonicalComponent F G := splitCentreParabolicLift_comp r
  let : Mono (fam.p P).hom.hom := Over.mono_of_mono_left _
  let : IsAffineHom (canonicalTorus F G).X.hom :=
    (isSplitComponent_canonicalComponent F G).1.1.1.isAffineHom
  let : IsAffine (canonicalTorus F G).X.left :=
    isAffine_of_isAffineHom (canonicalTorus F G).X.hom
  let : LocallyOfFiniteType (fam.P P).X.hom :=
    (fam.isCompatible P).parabolic.isClosedSubgroup.locallyOfFiniteType
  have hjc : IsCentral j := CoverPreimage.isCentral_of_comp_mono
    (isSplitComponent_canonicalComponent F G).isCentralSplitTorus.isCentral (fam.p P) j hj
  rw [relativeParameterSpace_eq_ker_centralRestriction r, LinearMap.mem_ker,
    realCharacterParameterPullback_tmul,
    Lie.adjointDeterminantCharacter_restrict_eq_zero_of_isCentral _ _ hjc,
    TensorProduct.tmul_zero]

omit [NumberField F] in
private theorem exists_positive_adjointDeterminant_log (P : StandardIndex F G fam.i fam.ν)
    (hP : P ≠ fam.top) :
    ∃ H : RealCharacterDual F (fam.P P), 0 <
      H (Lie.adjointDeterminantCharacter (fam.P P)) := by
  classical
  let r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P) :=
    ⟨⟨fam.T, fam.i, fam.ν, P.val, fam.f P⟩, fam.isCompatible P⟩
  let pairing := (latticePairing (fam.A P)).flip r.splitComponentCocharacter
  let restriction := (rationalCharacters.equivCharacterLattice (fam.A P)).toAddMonoidHom.comp
    (characterRestrict (fam.a P ≫ fam.l P))
  let H : RealCharacterDual F (fam.P P) :=
    (Int.castAddHom ℝ).comp (pairing.toAddMonoidHom.comp restriction)
  refine ⟨H, ?_⟩
  change 0 < (pairing (rationalCharacters.equivCharacterLattice (fam.A P)
    (characterRestrict (fam.a P ≫ fam.l P) (Lie.adjointDeterminantCharacter (fam.P P)))) : ℝ)
  rw [fam.characterRestrict_adjointDeterminantCharacter_splitComponent]
  have hf := fam.maximalSplit.isSplitSubtorus.1.finite_positiveRelativeRoots fam.i fam.ν
  have hs : ¬ simpleRelativeRoots fam.i fam.ν ⊆ P.val :=
    fun h => hP (Subtype.ext (Set.Subset.antisymm P.property h))
  obtain ⟨α, hα, hαP⟩ := Set.not_subset.mp hs
  have hp (β : characterLattice fam.T) (hβ : β ∈ positiveRelativeRoots fam.i fam.ν) :
      0 ≤ pairing (fam.f P ≫ β) := by
    rcases r.restrict_positive_eq_zero_or_mem hβ with hz | hh
    · change 0 ≤ pairing (r.data.f ≫ β)
      rw [hz, map_zero]
    · exact hh.2.le
  have hpα : 0 < pairing (fam.f P ≫ α) :=
    (r.restrict_mem_intrinsicPositiveRoots hα hαP).2
  have hpos : 0 < pairing (fam.positiveRootSum P) := by
    rw [positiveRootSum, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum]
    apply Finset.sum_pos'
    · intro β hβ
      rw [map_nsmul]
      exact nsmul_nonneg (hp β (hf.mem_toFinset.mp hβ)) _
    · have hαpos := simpleRelativeRoots_subset_positive fam.i fam.ν hα
      refine ⟨α, hf.mem_toFinset.mpr hαpos, ?_⟩
      have hD : 0 < Module.finrank F (weightSpace fam.i α) := by
        let : Nontrivial (weightSpace fam.i α) :=
          Submodule.nontrivial_iff_ne_bot.mpr hαpos.1.2
        exact Module.finrank_pos
      rw [map_nsmul, nsmul_eq_mul]
      exact mul_pos (by exact_mod_cast hD) hpα
  exact_mod_cast hpos

end StandardParabolicFamily

/-- For a proper standard parabolic, a fixed central generator in the Levi
enveloping algebra is shifted by a linear function nonzero on the relative
imaginary parameters. -/
def ProperParabolicCentreDirectionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (P : StandardIndex F G fam.i fam.ν)
    [IsClosedImmersion (fam.p P).hom.hom.left], P ≠ fam.top →
    let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F (fam.M P) (fam.leviSmooth P)
    let := smoothLieGroup F (fam.M P) (fam.leviSmooth P)
    let : LieGroup 𝓘(ℝ, smoothModel F (fam.leviDim P)) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F (fam.M P)) := LieGroup.of_le (n := ∞) (by simp)
    let LM := AdelicComplexLieAlgebra F (fam.M P) (fam.leviSmooth P)
    let ZM := AdelicEnvelopingCenter F (fam.M P) (fam.leviSmooth P)
    let differential := fun lam : ComplexCharacterParameter F (fam.P P) =>
      plotSmoothCharacterDifferential F (fam.M P) (fam.leviSmooth P)
        (leviParameterCharacter F (fam.l P) lam)
    ∃ (y : ZM) (shiftValue : ComplexCharacterParameter F (fam.P P) →ₗ[ℂ] ℂ),
      (∃ x : relativeParameterSpace (F := F) (fam.p P),
        shiftValue (imaginaryParameter F (fam.P P) x.val) ≠ 0) ∧
      ∀ lam (hbr : ∀ X Y : LM, differential lam ⁅X, Y⁆ = 0),
        centerShift (differential lam) hbr y = y + algebraMap ℂ ZM (shiftValue lam)

set_option maxHeartbeats 1600000 in
theorem properParabolicCentreDirection : ProperParabolicCentreDirectionStatement := by
  classical
  intro F _ _ G _ _ _ fam P _ hP _ _ _ _ LM ZM differential
  let M := fam.M P
  let l := fam.l P
  let hM := (fam.isCompatible P).levi.isConnectedReductive
  let hsmooth := fam.leviSmooth P
  let : Smooth M.X.hom := hM.smooth
  let : LocallyOfFiniteType M.X.hom := inferInstance
  obtain ⟨H, hH⟩ := fam.exists_positive_adjointDeterminant_log P hP
  obtain ⟨H_M, hHM⟩ := InducedInnerProductGram.realCharacterDualMap_surjective_of_levi
    (F := F) (fam.isCompatible P).levi H
  let e := positiveCentreLogEquiv F M hM
  let a := e.symm (Multiplicative.ofAdd H_M)
  have ha : characterLog F M a.val = H_M :=
    (positiveCentreLogEquiv_apply F M hM a).symm.trans (e.apply_symm_apply _)
  obtain ⟨c, hc, hc0, hcAdd, hcA, hc1⟩ := exists_smooth_canonicalCentreRay hsmooth hM a
  have hcLog : characterLog F (fam.P P) (map F M (fam.P P) l (ofInfinite F M (c 1))) = H := by
    rw [hc1, characterLog_map, ha, hHM]
  have hcComm (t : ℝ) (g : InfiniteAdelicGroupPoints F M) : Commute (c t) g := by
    have h : Commute (ofInfinite F M (c t)) (ofInfinite F M g) :=
      (Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F M (hcA t)) _).symm
    have hm := h.map (infinite F M).toMonoidHom
    change Commute (infinite F M (ofInfinite F M (c t))) (infinite F M (ofInfinite F M g)) at hm
    simpa only [infinite_ofInfinite] using hm
  let X : LM := (1 : ℂ) ⊗ₜ[ℝ] (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F (fam.leviDim P))
    c 0 (1 : ℝ))
  let y : ZM := ⟨UniversalEnvelopingAlgebra.ι ℂ X,
    centralCurveEnveloping F M hsmooth hM c hc hc0 hcComm⟩
  let shiftValue : ComplexCharacterParameter F (fam.P P) →ₗ[ℂ] ℂ :=
    ((complexParameterPairing F (fam.P P)).flip H)
  refine ⟨y, shiftValue, ?_, fun lam hbr => ?_⟩
  · let x : relativeParameterSpace (F := F) (fam.p P) :=
      ⟨_, fam.adjointDeterminant_relative P⟩
    refine ⟨x, ?_⟩
    change ((1 : ℝ) • Complex.I) * (H (Lie.adjointDeterminantCharacter (fam.P P)) : ℂ) ≠ 0
    rw [one_smul]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hH.ne')
  · have hD : differential lam X = shiftValue lam := by
      change plotSmoothCharacterDifferential F M hsmooth (leviParameterCharacter F l lam) X = _
      rw [show X = (1 : ℂ) ⊗ₜ[ℝ] (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F (fam.leviDim P))
        c 0 (1 : ℝ)) from rfl,
        plotSmoothCharacterDifferential_leviParameterCharacter_curve hsmooth l c hc hc0 hcAdd,
        hcLog, one_mul]
      rfl
    apply Subtype.ext
    change shift (differential lam) hbr (UniversalEnvelopingAlgebra.ι ℂ X) =
      UniversalEnvelopingAlgebra.ι ℂ X + algebraMap ℂ _ (shiftValue lam)
    rw [shift_ι, hD]

end Langlands.Global
