import Langlands.Global.AdelicEisensteinImaginaryHolomorphyStatement
import Langlands.Global.AdelicRelativeEisensteinHolomorphyAutomorphyStatement
import Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationStatement
import Langlands.Global.AdelicRelativeEisensteinContinuation
import Langlands.Global.AdelicNestedParabolicIntrinsicPresentation
import Langlands.Global.AdelicNestedLeviSquareIntegrableInduction
import Langlands.Global.AdelicEisensteinContinuationInputs
import Langlands.Global.AdelicInducedHarishChandraProof
import Langlands.Global.AdelicContinuousCuspidalProjectionProof
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Global.AdelicEisensteinConvergenceProof
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicIntertwiningLeviRestriction
import Langlands.Global.AdelicNestedSplitDensity
import Langlands.Global.AdelicWeakConstantTermLeviSiegelBound

/-! # Imaginary-axis continuation of relative Eisenstein series, from two inputs

The imaginary-axis continuation of relative Eisenstein series of square-integrable induced forms
(`RelativeEisensteinImaginaryContinuationStatement`) follows from the holomorphy of Eisenstein
series on the imaginary axis (`EisensteinImaginaryAxisHolomorphyStatement`, Lapid 2011,
Proposition 6) and the automorphy of continued relative Eisenstein series at holomorphic points
(`RelativeEisensteinHolomorphyAutomorphyStatement`). This module states the implication as
`RelativeEisensteinImaginaryContinuationReductionStatement` and proves it as
`relativeEisensteinImaginaryContinuationReduction`. The continuation is the one built by
`NestedLeviParabolic.relativeEisensteinContinuation` from the Eisenstein series of the Levi
`M_J` for the intrinsic parabolic `P_L ∩ M_J`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

/-- `EisensteinImaginaryAxisHolomorphyStatement` and
`RelativeEisensteinHolomorphyAutomorphyStatement` imply
`RelativeEisensteinImaginaryContinuationStatement`: the continuation, its domain containing the
imaginary axis and its agreement with the convergent relative series need only the first input
together with results on the Levi `M_J`, and the automorphy at imaginary parameters is the second
input at points of that domain. -/
def RelativeEisensteinImaginaryContinuationReductionStatement : Prop :=
  EisensteinImaginaryAxisHolomorphyStatement →
    RelativeEisensteinHolomorphyAutomorphyStatement →
      RelativeEisensteinImaginaryContinuationStatement

attribute [local instance] relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit
  relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot

set_option maxHeartbeats 4000000 in
/-- Lapid's Proposition 6 (`EisensteinImaginaryAxisHolomorphyStatement`) and the automorphy of
continued relative Eisenstein series at holomorphic points
(`RelativeEisensteinHolomorphyAutomorphyStatement`) imply
`RelativeEisensteinImaginaryContinuationStatement`. -/
theorem relativeEisensteinImaginaryContinuationReduction :
    RelativeEisensteinImaginaryContinuationReductionStatement := by
  intro hHolo hAuto F _ _ G _ _ _ fam L J hLJ t K hKL hKbot hKmax hKlevi N d rho hsmooth hrho
    ψ hψ
  -- Eisenstein continuation, holomorphic on the imaginary axis, for every parabolic.
  have hMero : EisensteinMeromorphicContinuationStatement.{0} :=
    eisensteinMeromorphicContinuation_of_induced_of_continuousCuspidalProjection
      inducedHarishChandraEquations continuousCuspidalProjectionExistence
  have hcont : EisensteinImaginaryContinuationStatement :=
    eisensteinImaginaryContinuationBridge hMero hHolo eisensteinAbsoluteConvergence
  -- Iwasawa coverage of the ambient and inherited compact subgroups.
  have hbot : fam.indexOfSimpleRoots ∅ = fam.bot :=
    Subtype.ext (Langlands.Aubert.General.RationalPointFamily.rootSet_empty fam.i fam.ν)
  have hKbot' : IsIwasawaCompact (fam.p fam.bot) K := hbot ▸ hKbot
  have hKJ : IsIwasawaCompact (fam.p J) K := fam.isIwasawaCompact_of_bot hKbot' J
  have hKMmax := hKlevi J
  have hKMbot : IsIwasawaCompact ((fam.intrinsicStandardFamily J).p
      (fam.intrinsicStandardFamily J).bot)
      (K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom) :=
    (fam.intrinsicLevi_isIwasawaCompact J hKbot' hKMmax).of_range_eq
      ((((fam.intrinsicStandardFamily J).isCompatible
        (fam.intrinsicStandardFamily J).bot).parabolic_eq.trans
        (Standard.isRepresentedBy_parabolicHom _ _ _).2.symm).symm)
  -- The intrinsic presentation of `P_L ∩ M_J` and its instances.
  let t' := t.intrinsicPresentation hLJ
  have : IsAffine t'.P.X.left :=
    (fam.intrinsicStandardFamily J).affineP (fam.intrinsicStandardIndex J L hLJ)
  have : LocallyOfFiniteType t'.P.X.hom :=
    (fam.intrinsicStandardFamily J).finiteTypeP (fam.intrinsicStandardIndex J L hLJ)
  have : IsClosedImmersion t'.p.hom.hom.left :=
    (fam.intrinsicStandardFamily J).isClosedImmersion_p (fam.intrinsicStandardIndex J L hLJ)
  have : IsAffine t'.M.X.left :=
    (fam.intrinsicStandardFamily J).affineM (fam.intrinsicStandardIndex J L hLJ)
  have : LocallyOfFiniteType t'.M.X.hom :=
    (fam.intrinsicStandardFamily J).finiteTypeM (fam.intrinsicStandardIndex J L hLJ)
  have hKM : IsIwasawaCompact t'.p
      (K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom) :=
    t.intrinsicPresentation_isIwasawaCompact hLJ hKbot' hKMmax
  have hK' : IsIwasawaCompact (t.inclusion ≫ fam.p J) K := by
    rw [t.inclusion_comp]
    exact hKL
  have htwist : ∀ lam, hK'.parameterTwist ψ lam = hKL.parameterTwist ψ lam := by
    have key : ∀ (q : fam.P L ⟶ G), q = fam.p L → ∀ (h₁ : IsIwasawaCompact q K) lam,
        h₁.parameterTwist ψ lam = hKL.parameterTwist ψ lam := by
      intro q hq h₁ lam
      subst hq
      rfl
    exact key _ t.inclusion_comp hK'
  -- The data of `ψ` needed by the continuation along the Levi `M_J`.
  have hρM : IsClosedSubgroup (rho.restrict (fam.l J ≫ fam.p J)) :=
    (fam.isClosedSubgroup_levi J).comp hrho
  have hrat : IsLeftInvariantUnder F G (rationalImage F (t'.inclusion ≫ fam.p J)) ψ := by
    intro x hx g
    have hx' : x ∈ rationalImage F (fam.p L) := by
      rw [← t.inclusion_comp]
      exact hx
    exact hψ.1.1 x (fam.rationalImage_le_parabolicQuotientSubgroup_of_le le_rfl hx') g
  have hu : ∀ u : AdelicGroupPoints F (fam.U J), ∀ g,
      ψ (map F (fam.U J) G (fam.iU J ≫ fam.p J) u * g) = ψ g := by
    intro u g
    apply hψ.1.1
    apply Subgroup.mem_sup_left
    exact fam.radical_le_of_le hLJ _ ⟨u, rfl⟩
  have hslice : ∀ k : K, IsSquareIntegrableInducedForm
      (K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom) hKM.isCompact
      (rho.restrict (fam.l J ≫ fam.p J)) (fam.leviSmooth J)
      (adelicDifferentialCommutator_of_smooth F (fam.M J) (fam.leviSmooth J)) t'.p t'.iU t'.l
      (fun m => normalizedLeviValue (fam.p J) (fam.l J) ψ m k.val) := by
    intro k
    have h := fam.nestedLeviSquareIntegrableInduction hLJ hKL.isCompact rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) hKmax hKMmax hKMbot hrho ψ hψ 0 k
    have heq : fam.normalizedRelativeLeviSlice 0 k ψ =
        fun m => normalizedLeviValue (fam.p J) (fam.l J) ψ m k.val := by
      funext m
      have hb : (fam.relativeSplitCoordinatesEquiv J).symm
          (0 : fam.relativeSimpleRoots J → ℝ) = 1 := by
        let e := (fam.relativeCorootHaar J).choose
        apply (fam.relativeSplitCoordinatesEquiv J).injective
        rw [(fam.relativeSplitCoordinatesEquiv J).apply_symm_apply]
        change 0 = (e 1).toAdd
        rw [map_one]
        rfl
      have h0 : fam.relativeParabolicSplitPoint J 1 = 1 := by
        simp [StandardParabolicFamily.relativeParabolicSplitPoint]
      unfold StandardParabolicFamily.normalizedRelativeLeviSlice normalizedLeviValue
      rw [fam.relativeSplitAdelicPoint_zero J, hb, h0, one_mul, one_mul,
        parameterPower_neg, map_comp_apply_of_hom]
      rfl
    rw [heq] at h
    exact h
  -- The continuation along the Levi `M_J`.
  obtain ⟨n, v, Fv, Dv, C, S, D, -, -, -, hDimag, hS, -, R, hR⟩ :=
    t'.relativeEisensteinContinuation hK' hKM ((fam.intrinsicStandardFamily J).a
      (fam.intrinsicStandardIndex J L hLJ))
      ⟨⟨(fam.intrinsicStandardFamily J).T, (fam.intrinsicStandardFamily J).i,
        (fam.intrinsicStandardFamily J).ν, (fam.intrinsicStandardIndex J L hLJ).val,
        (fam.intrinsicStandardFamily J).f (fam.intrinsicStandardIndex J L hLJ)⟩,
        (fam.intrinsicStandardFamily J).isCompatible (fam.intrinsicStandardIndex J L hLJ)⟩
      ((fam.intrinsicStandardFamily J).isCompatible
        (fam.intrinsicStandardIndex J L hLJ)).splitComponent.1.isSplitSubtorus.1
      fam.maximalSplit.isSplitSubtorus.1 rho (fam.leviSmooth J)
      hcont hLJ hKJ hKmax hKMmax hρM (fun _ hm => hm) ψ hψ.1.2.1 hψ.1.2.2.1 hrat hu hslice
  -- The restriction along the ambient parabolic is the intrinsic parameter equivalence.
  have hamb : t'.ambientParabolicHom = fam.intrinsicNestedParabolicHom hLJ := by
    have := fam.isClosedImmersion_p L
    apply cancel_mono_of_left (fam.p L)
    rw [fam.intrinsicNestedParabolicHom_comp hLJ, ← t.inclusion_comp]
    exact t'.ambientParabolicHom_comp =≫ fam.p J
  have hπ : ∀ lam, parameterRestrict (F := F) t'.ambientParabolicHom lam =
      fam.intrinsicNestedParameterEquiv hLJ lam := by
    intro lam
    rw [hamb, ← fam.intrinsicNestedParameterEquiv_toLinearMap hLJ]
    rfl
  -- Regularity, summability and automorphy at imaginary parameters.
  refine ⟨S, D, hDimag, hS, ⟨R, fun mu hmu => ?_⟩, fun x => hAuto F G fam L J hLJ t K hKL hKbot
    hKmax hKlevi rho hsmooth hrho ψ hψ.1 S D hS ⟨R, fun mu hmu => ?_⟩ _ (hDimag ⟨x, rfl⟩)⟩
  · have h := hR mu (by rw [hπ]; exact hmu)
    rw [← htwist]
    exact ⟨h.2, h.1⟩
  · have h := hR mu (by rw [hπ]; exact hmu)
    rw [← htwist]
    exact h.1

end Langlands.Global
