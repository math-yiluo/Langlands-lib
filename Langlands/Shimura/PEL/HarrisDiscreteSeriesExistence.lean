import Langlands.Shimura.PEL.HarrisDiscreteSeriesPositiveMultiplier
import Langlands.Shimura.PEL.HarrisSignedInducedCentre
import Langlands.Shimura.PEL.HarrisSignedInducedFinitePart
import Langlands.Shimura.PEL.HarrisSignedNormOneExtension

/-! # Existence of a Harris discrete-series packet member

See the paired Markdown.
-/

noncomputable section

open NumberField Algebra MeasureTheory MeasureTheory.Measure
open Langlands.Algebra Langlands.Archimedean Langlands.Archimedean.Kostant
open scoped Classical InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F]
  -- Use the field's local ring instance in the rank condition of the statement.
  [@IsQuadraticExtension E F _
    (@commRing_strongRankCondition E (@Field.toCommRing E ‹Field E›)
      (@IsLocalRing.toNontrivial E
        (@CommSemiring.toSemiring E (@Semifield.toCommSemiring E (@Field.toSemifield E ‹Field E›)))
        (@Field.instIsLocalRing E ‹Field E›))) _ _]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]

local notation "I" => E →+* ℝ

section Restriction

variable {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

private theorem extendNormOneLieAction_apply_inclusion
    {S : Type} [AddCommGroup S] [Module ℂ S] (s : ℂ)
    (ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ S) (Y : HarrisUnitaryLieAlgebra n I) :
    extendNormOneLieAction D C s ξ (normOneLieInclusion D C Y) = ξ Y := by
  let φ := D.complexLieChartEquiv C
  change ξ (normOneLieProjection D C (normOneLieInclusion D C Y)) +
    ((φ (φ.symm (harrisUnitaryLieInclusion n I Y))).factor / 2 * s) • 1 = ξ Y
  rw [normOneLieProjection_inclusion, LieEquiv.apply_symm_apply]
  change ξ Y + ((0 : ℂ) / 2 * s) • 1 = ξ Y
  rw [zero_div, zero_mul, zero_smul, add_zero]

set_option maxHeartbeats 900000 in
private theorem exists_lift_restrictedPlace_eq_smul
    (P : RealRepresentation.{u,v,w,0} D C)
    {S : Type} [AddCommGroup S] [Module ℂ S]
    (ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ S)
    (e : P.finitePart.toSubmodule ≃ₗ[ℂ] S)
    (hLie : P.lie.comp (normOneLieInclusion D C) = e.symm.lieConj.toLieHom.comp ξ)
    (hInf : HasInfinitesimalCharacter P.lie) (i : I) (z : VermaGL.center n) :
    ∃ c : ℂ, UniversalEnvelopingAlgebra.lift ℂ (ξ.comp (harrisMatrixPlaceLie n I i)) z =
      c • 1 := by
  let ψ := harrisMatrixPlaceLie n I i
  let Z := LieEnvelopingEquiv.map ψ z.val
  let b := e.symm.conjAlgEquiv ℂ
  let ξ₁ := P.lie.comp (normOneLieInclusion D C)
  have hLift : UniversalEnvelopingAlgebra.lift ℂ ξ₁ =
      b.toAlgHom.comp (UniversalEnvelopingAlgebra.lift ℂ ξ) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change UniversalEnvelopingAlgebra.lift ℂ ξ₁ (UniversalEnvelopingAlgebra.ι ℂ X) =
      b (UniversalEnvelopingAlgebra.lift ℂ ξ (UniversalEnvelopingAlgebra.ι ℂ X))
    calc
      _ = ξ₁ X := UniversalEnvelopingAlgebra.lift_ι_apply ℂ ξ₁ X
      _ = b (ξ X) := DFunLike.congr_fun hLie X
      _ = _ := congrArg b (UniversalEnvelopingAlgebra.lift_ι_apply ℂ ξ X).symm
  obtain ⟨c, hc⟩ := hInf (harrisLowerPlaceCenter D C i z).val
    (harrisLowerPlaceCenter D C i z).property
  have hc₁ : UniversalEnvelopingAlgebra.lift ℂ ξ₁ Z = c • 1 := calc
    _ = UniversalEnvelopingAlgebra.lift ℂ (ξ₁.comp ψ) z :=
      (DFunLike.congr_fun (lift_comp_lieEnvelopingMap ξ₁ ψ) z.val).symm
    _ = UniversalEnvelopingAlgebra.lift ℂ P.lie (harrisLowerPlaceCenter D C i z) :=
      DFunLike.congr_fun (lift_comp_lieEnvelopingMap P.lie (harrisLowerPlaceLie D C i)) z.val
    _ = _ := hc.trans (Algebra.algebraMap_eq_smul_one c)
  have hb : b (c • 1) = c • 1 := by rw [map_smul, _root_.map_one]
  have hc₂ : UniversalEnvelopingAlgebra.lift ℂ ξ Z = c • 1 :=
    b.injective ((DFunLike.congr_fun hLift Z).symm.trans (hc₁.trans hb.symm))
  exact ⟨c, (DFunLike.congr_fun (lift_comp_lieEnvelopingMap ξ ψ) z.val).trans hc₂⟩

end Restriction

private theorem end_eq_smul_one_of_surjective_intertwiner
    {S T : Type} [AddCommGroup S] [AddCommGroup T] [Module ℂ S] [Module ℂ T]
    (p : S →ₗ[ℂ] T) (hp : Function.Surjective p)
    {B : Module.End ℂ S} {B' : Module.End ℂ T}
    (h : ∀ x, p (B x) = B' (p x)) {c : ℂ} (hc : B = c • 1) :
    B' = c • 1 := by
  subst B
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hp y
  exact (h x).symm.trans (p.map_smul c x)

section Signed

variable (D : CentralSimpleUnitaryData E F A 2)
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution 2 Φ)

local notation "σ" => D.rationalInvolution
local notation "G₁" => ↥(normOne σ)
local notation "L₁" => HarrisUnitaryLieAlgebra 2 I

section TensorPlace

variable (hplace : ∀ i : E →+* ℝ, i = C.distinguished)
  {J : Type} [Fintype J] (eI : (E →+* ℝ) ≃ J)
  (wt : Fin 2 → ℤ) (hwt : Antitone wt)
  (ew : {i : J // i ≠ eI C.distinguished} → Fin 2 → ℕ)
  (cw : {i : J // i ≠ eI C.distinguished} → ℤ)

local notation "ξ" => harrisSignedInducedLie D C hplace eI wt hwt ew cw
local notation "p" => harrisSignedInducedFirstProjection D C hplace eI wt hwt ew cw
local notation "δT" => harrisCompactTensorLie (m := 0) wt hwt (d := eI C.distinguished) ew cw
local notation "eL" => harrisUnitaryLiePlaceReindex (n := 2) eI

set_option maxHeartbeats 1800000 in
private theorem lift_signedTensorPlace_eq_smul (i : I) (z : VermaGL.center 2) (c : ℂ)
    (hc : UniversalEnvelopingAlgebra.lift ℂ ((ξ).comp (harrisMatrixPlaceLie 2 I i)) z =
      c • (1 : Module.End ℂ _)) :
    UniversalEnvelopingAlgebra.lift ℂ ((δT).comp (harrisMatrixPlaceLie 2 J (eI i))) z =
      c • (1 : Module.End ℂ _) := by
  let ψ := harrisMatrixPlaceLie 2 I i
  let Z := LieEnvelopingEquiv.map ψ z.val
  let δ₁ := (δT).comp (eL).toLieHom
  let pr := p
  have hξ : UniversalEnvelopingAlgebra.lift ℂ ξ Z = c • (1 : Module.End ℂ _) :=
    (DFunLike.congr_fun (lift_comp_lieEnvelopingMap ξ ψ) z.val).symm.trans hc
  have hp : Function.Surjective pr :=
    surjective_harrisSignedInducedFirstProjection D C hplace eI wt hwt ew cw
  have hpr x : pr (UniversalEnvelopingAlgebra.lift ℂ ξ Z x) =
      UniversalEnvelopingAlgebra.lift ℂ δ₁ Z (pr x) :=
    harrisSignedInducedLift_first D C hplace eI wt hwt ew cw Z x
  have hδ : UniversalEnvelopingAlgebra.lift ℂ δ₁ Z = c • (1 : Module.End ℂ _) :=
    end_eq_smul_one_of_surjective_intertwiner pr hp hpr hξ
  have hre : δ₁.comp ψ = (δT).comp (harrisMatrixPlaceLie 2 J (eI i)) := by
    apply LieHom.ext
    intro Y
    exact congrArg (⇑(δT)) (harrisUnitaryLiePlaceReindex_harrisMatrixPlaceLie eI i Y)
  have hcomp := DFunLike.congr_fun (lift_comp_lieEnvelopingMap δ₁ ψ) z.val
  exact (congrArg (fun δ => UniversalEnvelopingAlgebra.lift ℂ δ z.val) hre).symm.trans
    (hcomp.trans hδ)

end TensorPlace

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 400000 in
private theorem harrisDiscreteSeriesExistence_singlePlace
    (hplace : ∀ i : I, i = C.distinguished) :
    HarrisDiscreteSeriesExistenceStatement.{u,v,w,a,h} D C ρ := by
  intro hρ χ hχ μ hμ
  let : μ.IsHaarMeasure := hμ
  let : Module.Finite ℚ A := D.finite_rat
  obtain ⟨x, μw, hx, hμw⟩ := exists_harrisCoefficientIntegralHighestWeight D C ρ hρ
  obtain ⟨f, wtD, hf, _, _⟩ := exists_harrisCoefficientDualIntegralHighestWeight D C ρ hρ
  let wt : Fin 2 → ℤ := fun j => -μw C.distinguished j.rev
  have hwt : Antitone wt := fun a b hab => neg_le_neg (hμw _ (Fin.rev_le_rev.mpr hab))
  let eI := Fintype.equivFin I
  let ew : {j // j ≠ eI C.distinguished} → Fin 2 → ℕ := fun _ _ => 0
  let cw : {j // j ≠ eI C.distinguished} → ℤ := fun _ => 0
  let : CompleteSpace (HarrisBallDiscreteSeriesSpace wt hwt) :=
    IsComplete.completeSpace_coe ((Submodule.isClosed_topologicalClosure _).isComplete)
  have hB : ∑ j, wt j = ∑ p, wtD C.distinguished p := by
    rw [sum_harrisCoefficientDualWeight_eq_neg D C ρ hρ x μw hx f wtD hf,
      ← Finset.sum_neg_distrib]
    exact Equiv.sum_comp Fin.revPerm (fun j => -μw C.distinguished j)
  let π := harrisSignedInducedAction D C hplace eI wt hwt ew cw
  let ξ := harrisSignedInducedLie D C hplace eI wt hwt ew cw
  have hπ := isContinuousRepresentation_harrisSignedInducedAction D C hplace eI wt hwt ew cw
  have hirr := isTopologicallyIrreducible_harrisSignedInducedAction D C hplace eI wt hwt ew cw
  have hadm := isAdmissibleGKModule_harrisSignedInducedAction D C hplace eI wt hwt ew cw
  have hGK := isGKModule_harrisSignedInducedLie D C hplace eI wt hwt ew cw
  have hdiff := hasDerivAt_harrisSignedInducedAction D C hplace eI wt hwt ew cw
  have hcen := harrisSignedInducedAction_centralCharacter D C hplace eI wt hwt ew cw ρ χ hχ f wtD hf hB
  have hcont : Continuous χ⁻¹ := (continuous_coefficientCharacter D ρ hρ χ hχ).inv
  let s := deriv (fun t => (χ⁻¹ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) 0
  have hs := hasDerivAt_positiveScalarCharacter σ χ⁻¹ hcont
  let P : RealRepresentation.{u,v,w,0} D C :=
    signedNormOneExtension D C π hπ hirr hadm ξ hGK hdiff χ⁻¹ s hcont hs
  have hZ : HasCentralCharacter σ P.linearAction χ⁻¹ :=
    (hasCentralCharacter_extendNormOneAction_iff σ χ⁻¹ π).mpr hcen
  let e : P.finitePart.toSubmodule ≃ₗ[ℂ]
      (FiniteVectors.subrepresentation (harrisNormOneCompactAction D C π)).toSubmodule :=
    LinearEquiv.ofEq _ _ (finitePart_extendNormOneAction D C χ⁻¹ π (by decide))
  let inc := normOneLieInclusion D C
  have hLie : P.lie.comp inc = e.symm.lieConj.toLieHom.comp ξ := by
    apply LieHom.ext
    intro Y
    change e.symm.lieConj (extendNormOneLieAction D C s ξ (inc Y)) = e.symm.lieConj (ξ Y)
    exact congrArg (⇑e.symm.lieConj) (extendNormOneLieAction_apply_inclusion D C s ξ Y)
  have hInf := harrisFinitePartInfinitesimalCharacter D C χ⁻¹ P hZ
  have hinf : HasCommonInfinitesimalCharacter ((coefficientDualLie D ρ).comp inc) ξ := by
    apply (hasCommonInfinitesimalCharacter_iff_harrisMatrixPlace 2 I _ _).mpr
    intro i
    have hi := hplace i
    subst i
    intro z
    obtain ⟨c, hc⟩ := exists_lift_restrictedPlace_eq_smul D C P ξ e hLie hInf C.distinguished z
    have hcT := lift_signedTensorPlace_eq_smul D C hplace eI wt hwt ew cw C.distinguished z c hc
    let : DecidableEq (Fin (Fintype.card I)) := fun i j => Classical.propDecidable (i = j)
    have hchar := harrisCompactTensorLie_place_distinguished (m := 0) wt hwt ew cw z hcT
    change c = VermaShifted.character 2 (harrisBallRightWeight (fun j => -μw C.distinguished j.rev))
      (VermaShifted.transposeCenter 2 z) at hchar
    rw [character_harrisBallRightWeight] at hchar
    refine ⟨c, ?_, hc⟩
    have hcoef := lift_harrisCoefficientDualPlaceLie_eq_rightCharacter D C ρ hρ x μw hx C.distinguished z
    rw [harrisCoefficientDualPlaceLie_eq_comp, ← hchar] at hcoef
    exact hcoef
  have hP : IsPacketMember D C ρ μ χ P :=
    isPacketMember_signedNormOneExtension D C ρ π hπ hirr hadm ξ hGK hdiff μ χ hρ hχ hcont s hs
      (inner_harrisSignedInducedAction D C hplace eI wt hwt ew cw)
      (fun x y => memLp_harrisSignedInducedAction D C hplace eI wt hwt ew cw μ x.val y.val)
      hcen hinf
  exact RealRepresentation.exists_isPacketMember_ulift (P₀ := P) (hP := hP)

end Signed

variable {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  [FiniteDimensional L W]

/-- Every Harris packet in the specified real setting has a discrete-series member. -/
theorem harrisDiscreteSeriesExistence :
    HarrisDiscreteSeriesExistenceStatement.{u,v,w,a,h} D C ρ := by
  apply harrisDiscreteSeriesExistence_of_singlePlace
  intro hn hplace
  subst n
  exact harrisDiscreteSeriesExistence_singlePlace D C ρ hplace

end Langlands.Shimura.KottwitzReal
