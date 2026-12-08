import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzMatsushimaTrace
import Langlands.Shimura.PEL.HarrisKottwitzRealInputs

/-! # The automorphic cohomology trace for one Harris Shimura variety

The alternating finite Hecke trace on automorphic cohomology is the one-copy
quantity in Kottwitz's spectral comparison after projection to the given
archimedean central character. It uses the Matsushima decomposition (Kottwitz,
Invent. Math. 108 (1992), §1, printed p. 655) and the archimedean weights in
Lemma 4.2 (printed pp. 660–661) and (5.4) (printed p. 663).
-/

noncomputable section

open NumberField _root_.Algebra MeasureTheory
open Langlands.Global
open Langlands.Shimura.CompactOpenLevel
open Langlands.Shimura.KottwitzReal
open Langlands.Shimura.LevelHecke (LevelHeckeAlgebra)

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  [Algebra K ℂ] (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (U : SmallCMLevel D)

set_option hygiene false in
local notation "KU" => (inverseOpposite U.obj).subgroup

set_option hygiene false in
local notation "automorphicCohomology(" χ ", " i ")" =>
  D.automorphicCharacterCohomologyAction C (D.positiveRealScalarStabilizer C) χ
    (D.positiveRealScalarStabilizer_commute C) (D.positiveRealScalarStabilizer_ad C) ρ i

set_option hygiene false in
local notation "finiteTest(" ι ", " s ", " c ", " f ")" =>
  KottwitzGlobal.heckeConvolution ι (levelHeckeCombination (inverseOpposite U.obj) R s c)
    (KottwitzGlobal.splitLocalTest D.rationalInvolution p₀ Kaway f)

set_option linter.unusedVariables false in
/-- **One-copy automorphic cohomology trace.** For a centrally covariant real test of
trace `ep(P ⊗ ξ) / N` in the required central character, the alternating trace of `h ∘ f`
on the `K_U`-fixed automorphic cohomology equals `N` times the geometric side. The Hecke
test has coefficients from `K` embedded in `ℂ` via `R`. -/
def CMHarrisKottwitzAutomorphicCohomologyTraceStatement : Prop :=
  D.IsDivision →
  ∀ (s : Finset D.rationalInvolution.FiniteAdelicPoints)
    (c : D.rationalInvolution.FiniteAdelicPoints → K)
    (p₀ : ℕ) [Fact p₀.Prime]
    {Lp : Subgroup (D.rationalInvolution.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))}
    (Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀))
    (hsplit : (KU).map
        (D.rationalInvolution.finiteAdelicPointsSplit p₀
          (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (D.rationalInvolution.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
    (f : LevelHeckeAlgebra ℚ Lp)
    (R : Type) [Field R] [Algebra K R] (ι : R →+* ℂ),
    ι.comp (algebraMap K R) = algebraMap K ℂ →
    ∀ (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
      (μ₁ : Measure (normOne D.rationalInvolution)) [μ₁.IsHaarMeasure]
      (fInf : TestFunction D.rationalInvolution χ) (N : ℕ),
      HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ →
      0 < N →
      IsCentrallyCovariant D fInf →
      (∀ P : RealRepresentation.{0, 0, 0, 0} D C,
        HasCentralCharacter D.rationalInvolution P.linearAction χ⁻¹ →
        P.HasTrace μ₁ fInf.toFun (eulerPoincare D C ρ P / (N : ℂ))) →
      ∀ (μH : Measure (KottwitzGlobal.QuotientPoints D.rationalInvolution)),
        KottwitzGlobal.IsProductHaar D.rationalInvolution μ₁ KU μH →
        ∀ Γ : KottwitzGlobal.GeometricSide D.rationalInvolution μH fInf.toFun
            finiteTest(ι, s, c, f),
          (∑ i : Fin (2 * (n - 1) + 1), (-1 : ℂ) ^ i.val *
            LinearMap.trace ℂ _ (quotientDirectSumHeckeLocalOperator hsplit s c f
              fun χ₀ : positiveRealScalars →* ℂˣ => automorphicCohomology(χ₀, i.val))) =
            (N : ℂ) * Γ.value

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
