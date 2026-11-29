import Langlands.BaseChange.ExternalSphericalTraceWeights

/-! # Twisted traces of compact open subgroup indicators -/

noncomputable section

open MeasureTheory

namespace Langlands.BaseChange

open HarmonicAnalysis Hecke

universe uG uV

/-- The twisted trace of the indicator of a compact open subgroup, for a twisting
endomorphism fixing the vectors fixed by that subgroup, is the measure of the subgroup
times the dimension of its fixed vectors. A corner test acting on the fixed vectors by a
scalar has twisted trace that scalar times the twisted trace of the normalized indicator. -/
def UnitTwistedTraceStatement : Prop :=
  ∀ (G : Type uG) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G]
    (V : Type uV) [AddCommGroup V] [Module ℂ V]
    (μ : Measure G) [μ.IsHaarMeasure]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (A : Module.End ℂ V),
    ((∀ x ∈ fixedVectors ρ K.toSubgroup, A x = x) →
      twistedDistribution μ ρ hρ A (TestFunction.subgroupIndicator K hK) =
        (μ.real (K : Set G) : ℂ) * (Module.finrank ℂ (fixedVectors ρ K.toSubgroup) : ℂ)) ∧
    (∀ (f : HeckeAlgebra.Corner μ K hK) (c : ℂ),
      (∀ v, cornerAction μ ρ hρ.1 K hK f v = c • v) →
      let test (h : HeckeAlgebra.Corner μ K hK) : SchwartzBruhat G :=
        HeckeAlgebra.Corner.toHeckeAlgebra μ K hK h
      twistedDistribution μ ρ hρ A (test f) =
        c * (μ.real (K : Set G) : ℂ)⁻¹ *
          twistedDistribution μ ρ hρ A (TestFunction.subgroupIndicator K hK))

/-- Restrict the finite-rank operator to the fixed vectors, where it is a scalar. For
the corner test use the factorization through the normalized indicator. -/
theorem unitTwistedTrace : UnitTwistedTraceStatement.{uG, uV} := by
  intro G _ _ _ _ _ _ _ _ V _ _ μ _ ρ hρ K hK A
  constructor
  · intro hA
    let W := fixedVectors ρ K.toSubgroup
    have : Module.Finite ℂ W := hρ.2 K
    let I := integratedAction μ ρ hρ.1 (TestFunction.subgroupIndicator K hK)
    have hrange : (I.comp A).range ≤ W := by
      rintro _ ⟨v, rfl⟩
      exact integratedAction_mem_fixedVectors μ ρ hρ.1
        (TestFunction.subgroupIndicator_mem K hK) (A v)
    rw [twistedDistribution_apply, FiniteRankEnd.trace_eq_subspace _ W hrange]
    have hop : FiniteRankEnd.onSubspace (I.comp A) W hrange =
        (μ.real (K : Set G) : ℂ) • LinearMap.id := by
      ext w
      change I (A (w : V)) = (μ.real (K : Set G) : ℂ) • (w : V)
      rw [hA w w.2]
      exact integratedAction_subgroupIndicator_of_fixed μ ρ hρ.1 K hK w.2
    change LinearMap.trace ℂ W (FiniteRankEnd.onSubspace (I.comp A) W hrange) = _
    rw [hop, map_smul, LinearMap.trace_id, smul_eq_mul]
  · intro f c hc test
    have hop := integratedAction_corner_eq_smul_unit μ ρ hρ.1 K hK f c hc
    have hunit : integratedAction μ ρ hρ.1 (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK 1) =
        (μ.real (K : Set G) : ℂ)⁻¹ •
          integratedAction μ ρ hρ.1 (TestFunction.subgroupIndicator K hK) := by
      rw [HeckeAlgebra.Corner.toHeckeAlgebra_one]
      exact map_smul _ _ _
    rw [← smul_eq_mul, ← LinearMap.smul_apply, ← twistedDistribution_smul,
      twistedDistribution_apply, twistedDistribution_apply]
    apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    change (integratedAction μ ρ hρ.1 (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK f)).comp A =
      (integratedAction μ ρ hρ.1 (TestFunction.subgroupIndicator K hK)).comp
        ((c * (μ.real (K : Set G) : ℂ)⁻¹) • A)
    rw [hop, hunit, smul_smul, LinearMap.smul_comp, LinearMap.comp_smul]

end Langlands.BaseChange
