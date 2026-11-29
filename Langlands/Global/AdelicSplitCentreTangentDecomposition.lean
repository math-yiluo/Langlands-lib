import Langlands.Global.AdelicCentralLogParameter
import Langlands.Global.AdelicNormOneTangentFlow
import Langlands.Global.AdelicPrincipalQuotientProduct

/-! # Splitting off a positive central direction from an archimedean tangent -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped Classical CategoryTheory.MonObj Manifold ContDiff Matrix.Norms.Operator NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme InfiniteAdelicGroupPoints PositiveRealTorus RestrictionSplitCentre
  RepresentationGrowth

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Every actual positive split central point is the time-one value of a smooth
one-parameter subgroup in the archimedean points. -/
theorem exists_smooth_canonicalCentreRay {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hG : IsConnectedReductive G) (a : canonicalSubgroup F G) :
    let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hsmooth
    ∃ c : ℝ → InfiniteAdelicGroupPoints F G,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F d) ∞ c ∧ c 0 = 1 ∧
      (∀ s t, c (s + t) = c s * c t) ∧
      (∀ t, ofInfinite F G (c t) ∈ canonicalSubgroup F G) ∧
      ofInfinite F G (c 1) = a.val := by
  classical
  intro _ _
  let I := 𝓘(ℝ, smoothModel F d)
  let T := canonicalTorus F G
  let j := canonicalComponent F G
  have hT : IsSplitTorus T.toGrp := (isSplitComponent_canonicalComponent F G).1.1.1
  obtain ⟨W, _, ⟨e₀⟩⟩ := hT
  let : Fintype W := Fintype.ofFinite W
  let r := Fintype.card W
  let w : ULift (Fin r) ≃ W := Equiv.ulift.trans (Fintype.equivFin W).symm
  let e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift (Fin r)) :=
    e₀ ≪≫ LocalSplitCell.exponentEquivGroupIso _ (LinearEquiv.funCongrLeft ℤ ℤ w)
  let A (x : ULift (Fin r) → ℝ) := logarithmicPoint F G T j e x
  let p := (positiveCentreEquiv F G hG).symm a
  obtain ⟨y, hy⟩ := fullIntrinsic_surjective F T _ e p
  let v (i : ULift (Fin r)) := Real.log ((y i : ℝ≥0) : ℝ)
  have hAv : A v = a.val := by
    have hv : (fun i => expUnit (v i)) = y := funext fun i => expUnit_log (y i)
    change positivePointMap F G T j (fullIntrinsic F T _ e fun i => expUnit (v i)) = a.val
    rw [hv, hy]
    exact congrArg Subtype.val ((positiveCentreEquiv F G hG).apply_symm_apply a)
  let c (t : ℝ) := infinite F G (A (t • v))
  have hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c :=
    (contMDiff_infinite_logarithmicPoint F G T j e hsmooth).comp
      (ContinuousLinearMap.toSpanSingleton ℝ v).contDiff.contMDiff
  have hc0 : c 0 = 1 := by simp [c, A, logarithmicPoint_zero]
  have hcAdd (s t : ℝ) : c (s + t) = c s * c t := by
    simp only [c, A, add_smul, logarithmicPoint_add, map_mul]
  have hcPt (t : ℝ) : ofInfinite F G (c t) = A (t • v) := by
    have hf : finite F G (A (t • v)) = 1 := finite_positivePointMap F T j
      (isSplitComponent_canonicalComponent F G).1.1.1 _
    rw [ofInfinite_eq_pair, show c t = infinite F G (A (t • v)) from rfl, ← hf, pair_projections]
  have hcA (t : ℝ) : ofInfinite F G (c t) ∈ canonicalSubgroup F G := by
    rw [hcPt, canonicalSubgroup_eq_imageSubgroup F G]
    exact ⟨_, (fullIntrinsic F T _ e fun i => expUnit ((t • v) i)).property, rfl⟩
  refine ⟨c, hc, hc0, hcAdd, hcA, ?_⟩
  rw [hcPt, one_smul, hAv]

/-- Every real archimedean tangent is a norm-one tangent plus the initial tangent of a
smooth one-parameter subgroup of the actual positive split centre. -/
def SplitCentreTangentDecompositionStatement : Prop :=
  IsConnectedReductive G → ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom), IsClosedSubgroup rho →
    let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hsmooth
    ∀ X : smoothModel F d, ∃ (Y : smoothModel F d) (c : ℝ → InfiniteAdelicGroupPoints F G),
      (∀ χ, infiniteCharacterLogDifferential F G hsmooth χ Y = 0) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F d) ∞ c ∧ c 0 = 1 ∧
      (∀ s t, c (s + t) = c s * c t) ∧
      (∀ t, ofInfinite F G (c t) ∈ canonicalSubgroup F G) ∧
      let tangent : smoothModel F d := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F d) c 0 (1 : ℝ)
      X = Y + tangent

set_option maxHeartbeats 1600000 in
theorem splitCentreTangentDecomposition : SplitCentreTangentDecompositionStatement (F := F) (G := G) := by
  classical
  intro hG N d rho hsmooth hρ _ _ X
  let I := 𝓘(ℝ, smoothModel F d)
  obtain ⟨b, hb, hb0, hbAdd, hbX⟩ := Langlands.LinearLieGroup.exists_smoothOneParameter
    (A := ArchimedeanMatrix F N)
    (isClosedLinearRealization_matrixRealization_of_smooth F G hsmooth rho hρ) X
  let z := ofInfinite F G (b 1)
  let E := positiveCentreLogEquiv F G hG
  let a : canonicalSubgroup F G := E.symm (characterLogHom F G z)
  have hLog : characterLog F G a.val = characterLog F G z := by
    have h := E.apply_symm_apply (characterLogHom F G z)
    rw [show E a = characterLogHom F G a.val from positiveCentreLogEquiv_apply F G hG a] at h
    exact h
  obtain ⟨c, hc, hc0, hcAdd, hcA, hc1⟩ := exists_smooth_canonicalCentreRay hsmooth hG a
  let Z : smoothModel F d := mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ)
  refine ⟨X - Z, c, fun χ => ?_, hc, hc0, hcAdd, hcA, (sub_add_cancel X Z).symm⟩
  rw [map_sub, sub_eq_zero]
  have hbLog : characterLog F G z χ = infiniteCharacterLogDifferential F G hsmooth χ X := by
    have hbL := characterLog_of_smoothOneParameter F G hsmooth b hb hb0 hbAdd 1 χ
    rw [one_mul] at hbL
    exact hbL.trans (congrArg (fun Y : smoothModel F d =>
      infiniteCharacterLogDifferential F G hsmooth χ Y) hbX)
  have hcLog := characterLog_of_smoothOneParameter F G hsmooth c hc hc0 hcAdd 1 χ
  rw [one_mul, hc1, hLog] at hcLog
  exact hbLog.symm.trans hcLog

end Langlands.Global.AdelicGroupPoints
