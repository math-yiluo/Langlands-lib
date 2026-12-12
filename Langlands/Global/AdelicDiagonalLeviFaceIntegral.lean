import Langlands.Global.AdelicLeviFaceIntegral

/-! # The diagonal relative face is the ordinary split-shell integral -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints ArthurRelative

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)

local notation "R" => fam.relativeSimpleRoots Q
local notation "X" => (R → ℝ)
local notation "π" => levelProjection fam.connectedReductive fam.maximalSplit fam.ν fam.coroots Q.val

/-- The diagonal face integral equals the ordinary integral of the expansion over the
strict split shell. The face has no negative directions, so the equality holds for all
exponents, including those with zero coroot values. -/
def DiagonalLeviFaceIntegralStatement
    {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν) : Prop :=
  ∀ (d : fam.UnitaryPairingExpansion Q) (Tp S : V fam.T), Tp ∈ fam.coroots.realCorootSpan →
    d.relativeFaceIntegral (le_rfl : Q ≤ Q) Tp S =
      ∫ y in fam.characteristicCorootSplitShell Q Tp S, d.eval y

set_option maxHeartbeats 2300000 in
theorem relativeFaceIntegral_self_eq_integral : fam.DiagonalLeviFaceIntegralStatement Q := by
  classical
  intro d Tp S hTp
  let e := (Fintype.equivFin (R : Type)).symm
  let q := fam.relativeConeSplitIndex Q e (le_rfl : Q ≤ Q)
  let σ := MeasurableEquiv.piCongrLeft (fun _ : R => ℝ) q
  let J := {a // a ∈ fam.relativeConeFace Q e Q}
  let : IsEmpty J := ⟨fun a => (Finset.mem_filter.mp (e a.val).property).2 a.property⟩
  let i : J ↪ Fin (Fintype.card R) := Function.Embedding.subtype _
  let Shell := fam.characteristicCorootSplitShell Q Tp S
  let Base := fam.relativeConeFaceStrictBase Q e (le_rfl : Q ≤ Q) Tp S
  let b := fam.relativeConeFacePlacement Q e (le_rfl : Q ≤ Q) Tp
  have hσ : (fun y α => y (q.symm α)) = ⇑σ := by
    funext y α
    have he := MeasurableEquiv.piCongrLeft_apply_apply q (β := fun _ : R => ℝ) y (q.symm α)
    rw [q.apply_symm_apply] at he
    exact he.symm
  have hBase : Base = ⇑σ ⁻¹' Shell := by
    rw [← hσ]
    rfl
  have hb (y : _) (a : Fin (Fintype.card R)) : b y a = σ y (e a) := by
    change fam.weightCoordinate Q (π Tp + (fam.relativeSplitVector Q (fun α => y (q.symm α)) - π Tp))
      (e a) = _
    have he : π Tp + (fam.relativeSplitVector Q (fun α => y (q.symm α)) - π Tp) =
        fam.relativeSplitVector Q (fun α => y (q.symm α)) := by abel
    rw [he, fam.relativeSplitVector_weight, ← hσ]
  let term (lam : ComplexCharacterParameter F (fam.P Q)) (y : X) :=
    Complex.exp (∑ α, (y α : ℂ) * fam.corootValue Q lam α) *
      MvPolynomial.eval (fun α => (y α : ℂ)) (d.coefficient lam)
  obtain ⟨hCompact, hAE⟩ := fam.relativeSplitBaseChart Q Tp S hTp
  have hint (lam : ComplexCharacterParameter F (fam.P Q)) : IntegrableOn (term lam) Shell := by
    have hC : Continuous (term lam) := by
      refine Continuous.mul (Complex.continuous_exp.comp (continuous_finsetSum _ fun α _ => ?_)) ?_
      · exact (Complex.continuous_ofReal.comp (continuous_apply α)).mul continuous_const
      · exact (MvPolynomial.continuous_eval (d.coefficient lam)).comp
          (continuous_pi fun α => Complex.continuous_ofReal.comp (continuous_apply α))
    exact (hC.continuousOn.integrableOn_compact hCompact).congr_set_ae hAE
  have hEval : (∫ y in Shell, d.eval y) = ∑ lam ∈ d.exponents, ∫ y in Shell, term lam y :=
    integral_finsetSum _ fun lam _ => hint lam
  rw [hEval]
  unfold UnitaryPairingExpansion.relativeFaceIntegral
  dsimp only
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [← (volume_measurePreserving_piCongrLeft (fun _ : R => ℝ) q).setIntegral_preimage_emb
    σ.measurableEmbedding (term lam) Shell]
  unfold regularizedAffineFaceIntegral
  change (∫ y in Base, Complex.exp (∑ a, (fam.corootValue Q lam ∘ e) a * (b y a : ℂ)) *
    negativeOrthantRegularizedIntegral (fun a => (fam.corootValue Q lam ∘ e) (i a))
      (translatedFacePolynomial i (MvPolynomial.rename e.symm (d.coefficient lam)) (b y))) =
    ∫ y in σ ⁻¹' Shell, term lam (σ y)
  rw [hBase]
  apply integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have he (y : _) : (∑ a, (fam.corootValue Q lam ∘ e) a * (b y a : ℂ)) =
      ∑ α, (σ y α : ℂ) * fam.corootValue Q lam α := by
    refine Fintype.sum_equiv e _ _ fun a => ?_
    rw [Function.comp_apply, hb, mul_comm]
  have hPoly : negativeOrthantRegularizedIntegral (fun a => (fam.corootValue Q lam ∘ e) (i a))
      (translatedFacePolynomial i (MvPolynomial.rename e.symm (d.coefficient lam)) (b y)) =
        MvPolynomial.eval (fun α => (σ y α : ℂ)) (d.coefficient lam) := by
    let p := translatedFacePolynomial i (MvPolynomial.rename e.symm (d.coefficient lam)) (b y)
    calc
      _ = MvPolynomial.eval (fun a : J => ((0 : J → ℝ) a : ℂ)) p := by
        change negativeOrthantRegularizedIntegral _ p = _
        rw [negativeOrthantRegularizedIntegral, MvPolynomial.eval_eq']
        simp only [Finset.prod_of_isEmpty, mul_one]
      _ = _ := by
        dsimp only [p]
        rw [eval_translatedFacePolynomial i _ _ (0 : J → ℝ)]
        simp only [Finset.sum_of_isEmpty, add_zero, hb, MvPolynomial.eval_rename,
          Function.comp_def, Equiv.apply_symm_apply]
  rw [he, hPoly]

end Langlands.Global.StandardParabolicFamily
