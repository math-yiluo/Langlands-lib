import Langlands.Representation.RealReductive.ChamberExpansionExponentComparison
import Langlands.Representation.RealReductive.ParabolicZeroLeviSlice
import Langlands.Representation.RealReductive.ZeroReductiveProjection

/-! # Square integrability from a zero-Levi chamber expansion -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

/-- Given the coefficient asymptotics theorem, a centre-finite, compact-bifinite
function on the zero Levi is square-integrable if an expansion bounds all active
exponents above by a real form strictly negative on its nonzero closed chamber. -/
def ZeroLeviExpansionSquareIntegrabilityStatement : Prop :=
  CoefficientAsymptoticsStatement.{u, v} →
  P.zeroLevi.IsInnerType →
  ∀ (Q : ParabolicPair P.zeroLevi), Q.IsMinimal →
    ∀ (f : P.zeroLeviSubgroup → ℂ), IsEnvelopingCenterFiniteFunction P.zeroLevi f →
      IsKBifiniteFunction P.zeroLevi f →
      ∀ (E : CoefficientExpansion Q (P.zeroLevi.maximalCompact × P.zeroLevi.maximalCompact)),
        E.IsChamberExpansion f →
        ∀ lam : Module.Dual ℝ Q.splitPart,
          (∀ H ∈ Q.closedPositiveChamber, H ≠ 0 → lam H < 0) →
          (∀ ν ∈ E.exponents, ∀ H ∈ Q.openPositiveChamber, (ν H).re ≤ lam H) →
          ∀ [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup]
            (μ : Measure P.zeroLeviSubgroup), μ.IsHaarMeasure → MemLp f 2 μ

theorem zeroLeviExpansionSquareIntegrability :
    ZeroLeviExpansionSquareIntegrabilityStatement (P := P) := by
  intro hAsym hM Q hQ f hZ hK E hE lam hneg hbound _ _ μ hμ
  obtain ⟨F, hF, hfin, _, hLp, _⟩ :=
    hAsym 𝔸 P.zeroLeviSubgroup P.zeroLevi hM Q hQ f hZ hK
  have hlead := chamberExpansionExponentComparison E F f hE hF hfin lam hbound
  have htriv (a : P.zeroLevi.splitComponent) : (a : P.zeroLeviSubgroup) = 1 :=
    P.zeroLevi.eq_one_of_mem_zeroGroup_of_mem_splitComponent hM
      (P.zeroLevi_zeroGroup_eq_top ▸ Subgroup.mem_top _) a.property
  have hchar :
      ∃ χ : P.zeroLevi.splitComponent →* ℂˣ, Continuous χ ∧ (∀ a, ‖(χ a : ℂ)‖ = 1) ∧
        ∀ (a : P.zeroLevi.splitComponent) (g : P.zeroLeviSubgroup),
          f ((a : P.zeroLeviSubgroup) * g) = (χ a : ℂ) * f g := by
    refine ⟨1, continuous_const, by simp, fun a g => ?_⟩
    simp [htriv a]
  let _ : MeasurableSpace P.zeroLevi.zeroGroup := borel _
  let _ : BorelSpace P.zeroLevi.zeroGroup := ⟨rfl⟩
  let e := P.zeroLeviZeroGroupEquiv.symm
  let _ : μ.IsHaarMeasure := hμ
  have hν : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  have hsquare := (hLp hchar 2 (by norm_num) (μ.map e) hν).2 (fun η hη H hH hroot => by
    have hH₀ : H ≠ 0 := by
      obtain ⟨α, _, hα⟩ := hroot
      intro hz
      simp [hz] at hα
    have hlt := (hlead η hη H hH).trans_lt (hneg H hH hH₀)
    simpa using hlt)
  have hTwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [hTwo] at hsquare
  exact e.toHomeomorph.toMeasurableEquiv.memLp_map_measure_iff.mp hsquare

end Langlands.RealReductive.CoefficientExpansion
