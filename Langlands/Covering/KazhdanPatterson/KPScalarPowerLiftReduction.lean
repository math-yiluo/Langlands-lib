import Langlands.Covering.KazhdanPatterson.KPChangeLiftCentralCharacter
import Langlands.Covering.KazhdanPatterson.KPRankOneLiftExistence
import Langlands.Covering.KazhdanPatterson.KPDegreeOneLiftExistence

/-! # Reduction of lift existence to scalar power actions in higher rank -/

namespace Langlands.KazhdanPatterson

open MeasureTheory
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear (determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

/-- Existence when rank and degree exceed one, for square-integrable linear data
trivial on scalar roots of unity, specifying only the actions on scalar power lifts. -/
def KPHigherRankScalarPowerLiftStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    1 < n → ∀ r : ℕ, 1 < r →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      steinbergKPCocycle hc ψ n hn hA H 0
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      K.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (ω : Fˣ →* ℂˣ), (∀ a : Fˣ, a ^ n = 1 → ω a = 1) →
    (∀ z : Fˣ, ‖((ω z : ℂˣ) : ℂ)‖ = 1) →
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    let Rep := KPGenuineSmoothRep.{0, 0} G D.topology ε
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W),
      π.IsIrreducible → JacquetLanglands.IsSquareIntegrable π →
      HasScalarCharacter π GeneralLinear.scalar ω →
      ∃ L : Rep,
        (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) ∧
        (∀ (a : Fˣ) (v : L.obj), L.obj.representation (scalarPowerLift G n a) v = (ω a : ℂ) • v) ∧
        IsKPCharacterLift hn K H c D ε L.obj.representation π

/-- Reduction to the case with scalar power actions. -/
theorem kpSquareIntegrableLiftExistence_of_higherRankScalarPowerLift
    (h : KPHigherRankScalarPowerLiftStatement) : KPSquareIntegrableLiftExistenceStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ K G D ε ω ωt hε hcomp hω
  let : TopologicalSpace G.Extension := D.topology
  let : IsTopologicalGroup G.Extension := D.isTopologicalGroup
  let : MeasurableSpace (G.Extension ⧸ Subgroup.center G.Extension) := borel _
  let : BorelSpace (G.Extension ⧸ Subgroup.center G.Extension) := ⟨rfl⟩
  dsimp only
  intro W _ _ π hi hs hact
  rcases Nat.eq_or_lt_of_le hr with hr1 | hr1
  · subst r
    exact kpRankOneLiftExistence F n hζ hn hA H hH c hc ψ hψ D ε ω ωt hε hcomp hω W π hi hs hact
  rcases Nat.eq_or_lt_of_le (NeZero.pos n) with hn1 | hn1
  · subst n
    exact kpDegreeOneLiftExistence F hn hA H r hr c K D ε ω ωt hε hcomp hω W π hi hs hact
  have hsq := (squareIntegrable_of_unitary_scalarCharacter hr hi hs hact hω).1
  obtain ⟨L, hsL, hp, hl⟩ := h F n hζ hn hA H hH hn1 r hr1 c hc ψ hψ D ε ω
    (eq_one_of_scalarPowerLift_compatibility G hA hcomp) hω W π hi hsq hact
  have hskew := hilbertNormResiduePairing_skew hζ hH
  have hinv (a b : Fˣ) : H⁻¹ a b * H⁻¹ b a = 1 := by
    change (H a b)⁻¹ * (H b a)⁻¹ = 1
    rw [← hskew a b, mul_inv_cancel]
  have hK (t u : Fin r → Fˣ) : K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u :=
    steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun i => hψ (TypeARoot.simple i)) hinv t u
  have hG (t u : Fin r → Fˣ) : G (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
    dsimp only [G]
    rw [CentralTwoCocycle.pointwiseMul_apply, hK, determinantTwist_apply,
      determinant_diagonalUnits, determinant_diagonalUnits,
      torusPairing_apply, zpow_zero, mul_one, torusPairing_apply]
    rfl
  exact kpChangeLiftCentralCharacter F r hr n hn hA K H c hG hskew
    (hilbertNormResiduePairing_radical hζ hH) D ε ωt hε W π L hl hsL
    (fun a v => by rw [hcomp]; exact hp a v)

end Langlands.KazhdanPatterson
