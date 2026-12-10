import Langlands.BaseChange.CyclicInductionLeviLift
import Langlands.BaseChange.SteinbergRotationCosetTwist

/-! # The orbital shape recurrence on the compact germ tests -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko BushnellKutzko.SplitTypeJacquet GeneralLinear HarmonicAnalysis
open JacquetLanglands MeasureTheory QuotientIntegration RotationCosetTables
open SubfieldOrbitalDescent TraceFormula ValuativeRel

universe u v

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_sigmaCompactSpace

private theorem blockShape_eq_of_sizes {t : ℕ} {B C : BlockShape t}
    (hlen : B.length = C.length)
    (hsize : ∀ (i : Fin B.length) (j : Fin C.length), (i : ℕ) = j → B.size i = C.size j) :
    B = C := by
  cases B with
  | mk l b hb hbs =>
    cases C with
    | mk l' c hc hcs =>
      change l = l' at hlen
      subst l'
      have he : b = c := funext fun i => hsize i i rfl
      subst c
      rfl

private theorem eq_repeatShape_one_of_sizes {s t r : ℕ}
    (α : BlockShape s) (β : BlockShape t) (hN : 1 * (r * s) = t) (hr : 0 < r)
    (hlen : β.length = α.length)
    (hsize : ∀ (i : Fin β.length) (j : Fin α.length), (i : ℕ) = j → β.size i = r * α.size j) :
    β = repeatShape (scaleShape α r (r * s) rfl hr) 1 t hN := by
  apply blockShape_eq_of_sizes
  · simpa only [repeatShape_length, one_mul, scaleShape] using hlen
  · intro i j hij
    have hj : (j : ℕ) < α.length := by
      simpa only [repeatShape_length, one_mul, scaleShape] using j.isLt
    change β.size i = r * α.size ⟨(j : ℕ) % α.length, _⟩
    exact hsize i _ (hij.trans (Nat.mod_eq_of_lt hj).symm)

private theorem rotationCosetTest_zero_eq_parahoric {L : Type v} [Field L]
    [TopologicalSpace L] [ValuativeRel L] [IsNonarchimedeanLocalField L]
    {t : ℕ} (ht : 0 < t) {π : 𝒪[L]} (hπ : Irreducible π) (B : BlockShape t)
    [MeasurableSpace (GeneralLinear t L)] [BorelSpace (GeneralLinear t L)]
    (μ : Measure (GeneralLinear t L)) [μ.IsHaarMeasure]
    (hμ : μ (standardMaximalCompact L t) = 1) :
    open Classical in
    (rotationCosetTest hπ B 0 : GeneralLinear t L → ℂ) =
      fun x => (↑((μ (J0 L (blkOf B))).toReal⁻¹) : ℂ) *
        if x ∈ J0 L (blkOf B) then 1 else 0 := by
  classical
  cases t with
  | zero => omega
  | succ t =>
    funext x
    rw [← normalizedRotationTest_eq_rotationCosetTest hπ μ hμ, normalizedRotationTest_apply]
    simp only [rotationCosetIndicator, zpow_zero, inv_one, one_mul]

/-- Convert volume-normalized rotation and parahoric orbital values to the
index-normalized rotation tests for the compact germ expansion. -/
def HoweGermOrbitalTestsStatement : Prop := open Classical in
  ∀ (F : Type u) [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (L : Type v) [Field L] [TopologicalSpace L] [ValuativeRel L] [IsNonarchimedeanLocalField L]
    {n t s s' r r' e f' : ℕ} (hN : e * (r * s) = n + 1) (hN' : 1 * (r' * s') = t)
    (hr : 0 < r) (hr' : 0 < r') (_ht : 0 < t)
    {π : 𝒪[F]} (hπ : Irreducible π) {π' : 𝒪[L]} (hπ' : Irreducible π') (k : ℤ)
    (κ : Fˣ →* Circle) (_hκ : Continuous κ) (γ : GeneralLinear (n + 1) F)
    (_hγ : IsRegularSemisimple γ) (ν : Measure (LeftQuotient (glCentralizer γ)))
    [IsFiniteMeasureOnCompacts ν]
    (κ' : Lˣ →* Circle) (γ' : GeneralLinear t L) (ν' : Measure (LeftQuotient (glCentralizer γ')))
    [MeasurableSpace (GeneralLinear (n + 1) F)] [BorelSpace (GeneralLinear (n + 1) F)]
    (μ : Measure (GeneralLinear (n + 1) F)) [μ.IsHaarMeasure]
    (_hμ : μ (standardMaximalCompact F (n + 1)) = 1)
    [MeasurableSpace (GeneralLinear t L)] [BorelSpace (GeneralLinear t L)]
    (μ' : Measure (GeneralLinear t L)) [μ'.IsHaarMeasure]
    (_hμ' : μ' (standardMaximalCompact L t) = 1),
    let ω := κ.comp (determinant (n := n + 1))
    ∀ (hω : ∀ x ∈ glCentralizer γ, ω x = 1) (α : BlockShape s),
    let B := repeatShape (scaleShape α r (r * s) rfl hr) e (n + 1) hN
    let φ : GeneralLinear (n + 1) F → ℂ := fun x =>
      ((μ (J0 F (blkOf B))).toReal⁻¹ : ℝ) * rotationCosetIndicator hπ B k x
    let test' (α' : BlockShape s') :=
      rotationCosetTest hπ' (repeatShape (scaleShape α' r' (r' * s') rfl hr') 1 t hN') 0
    ((¬ ∀ i, f' ∣ α.size i) → weightedOrbitalIntegral ω γ hω ν φ = 0) →
    ((∀ i, f' ∣ α.size i) →
      ∃ (α' : BlockShape s') (β' : BlockShape t),
        α'.length = α.length ∧ β'.length = α'.length ∧
        (∀ (i : Fin α'.length) (j : Fin α.length), (i : ℕ) = j → f' * α'.size i = α.size j) ∧
        (∀ (i : Fin β'.length) (j : Fin α'.length), (i : ℕ) = j → β'.size i = r' * α'.size j) ∧
        (Integrable (weightedOrbitFunction ω γ hω φ) ν →
          weightedOrbitalIntegral ω γ hω ν φ = kappaOrbitalIntegral κ' γ' ν' (fun x =>
            ((μ' (J0 L (blkOf β'))).toReal⁻¹ : ℝ) * if x ∈ J0 L (blkOf β') then 1 else 0))) →
    ((¬ ∀ i, f' ∣ α.size i) → kappaOrbitalIntegral κ γ ν (rotationCosetTest hπ B k) = 0) ∧
    ((∀ i, f' ∣ α.size i) → ∃ α' : BlockShape s',
      α'.length = α.length ∧
      (∀ (i : Fin α'.length) (j : Fin α.length), (i : ℕ) = j → f' * α'.size i = α.size j) ∧
      kappaOrbitalIntegral κ γ ν (rotationCosetTest hπ B k) =
        kappaOrbitalIntegral κ' γ' ν' (test' α'))

theorem howeGermOrbitalTests : HoweGermOrbitalTestsStatement.{u,v} := by
  classical
  intro F _ _ _ _ L _ _ _ _ n t s s' r r' e f' hN hN' hr hr' ht π hπ π' hπ' k
    κ hκ γ hγ ν _ κ' γ' ν' _ _ μ _ hμ _ _ μ' _ hμ' ω hω α B φ test' hzero heq
  have hφ : (rotationCosetTest hπ B k : GeneralLinear (n + 1) F → ℂ) = φ := by
    rw [← normalizedRotationTest_eq_rotationCosetTest hπ μ hμ]
    funext x
    exact normalizedRotationTest_apply hπ B μ k x
  have hvalue : kappaOrbitalIntegral κ γ ν (rotationCosetTest hπ B k) =
      weightedOrbitalIntegral ω γ hω ν φ := by
    rw [hφ, kappaOrbitalIntegral, dite_eq_left hω]
  refine ⟨fun h => hvalue.trans (hzero h), ?_⟩
  intro hf
  obtain ⟨α', β', hlen, hlen', hsize, hsize', hrec⟩ := heq hf
  have hint : Integrable (weightedOrbitFunction ω γ hω φ) ν := by
    rw [← hφ]
    exact integrable_weightedOrbitFunction_of_isRegularSemisimple ω
      (hκ.comp Matrix.GeneralLinearGroup.continuous_det) γ hγ hω ν (rotationCosetTest hπ B k)
  have hβ : β' = repeatShape (scaleShape α' r' (r' * s') rfl hr') 1 t hN' :=
    eq_repeatShape_one_of_sizes α' β' hN' hr' hlen' hsize'
  subst β'
  refine ⟨α', hlen, hsize, hvalue.trans ((hrec hint).trans ?_)⟩
  have htest' := rotationCosetTest_zero_eq_parahoric ht hπ'
    (repeatShape (scaleShape α' r' (r' * s') rfl hr') 1 t hN') μ' hμ'
  change (test' α' : GeneralLinear t L → ℂ) = _ at htest'
  rw [htest']

end Langlands.BaseChange
