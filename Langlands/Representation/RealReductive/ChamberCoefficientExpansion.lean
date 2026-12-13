import Langlands.Representation.RealReductive.ChamberHolomorphicJets
import Langlands.Representation.RealReductive.CoefficientLogarithmicExpansion
import Langlands.Representation.RealReductive.CoefficientLeadingExponents

/-! # The absolutely convergent expansion on the open chamber -/

noncomputable section

set_option autoImplicit false

universe u v

open Set
open Langlands.Analysis
open scoped BigOperators ContDiff Manifold

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local instance chamberExpansionNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance chamberExpansionNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance chamberExpansionExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

variable {f : G → ℂ}

/-- The order-zero jet evaluated on the pullback of `f` by a pair of compact factors. -/
def compactTranslateJetEvaluation {A J : Type u} [Fintype A] [Fintype J]
    (c : Module.Basis J ℂ (compactTranslateSpace R f)) (N : ℕ)
    (k : R.maximalCompact × R.maximalCompact) :
    (BoundedSplitMonomial A N × J → ℂ) →L[ℂ] ℂ :=
  let t : compactTranslateSpace R f := ⟨biTranslate (k.1 : G) (k.2 : G) f,
    biTranslate_mem_compactTranslateSpace f k (mem_compactTranslateSpace f)⟩
  ∑ j, (c.repr t j) • ContinuousLinearMap.proj ((⟨0, by simp⟩ : BoundedSplitMonomial A N), j)

variable (hP : P.IsMinimal) {I : Type u} [Fintype I] (e : Module.Basis I ℝ P.centralSplitRange)

local notation "Δ" => P.simpleRestrictedRoots
local notation "L" => (P.chamberLogarithmicCoordinates hP e)

/-- The compact-translate evaluation of the real logarithmic jets gives the
original function at the indicated Cartan point. -/
theorem compactTranslateJetEvaluation_chamberLogarithmicJets
    (hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f)
    {J : Type u} [Fintype J] (c : Module.Basis J ℂ (compactTranslateSpace R f)) (N : ℕ)
    (H : P.splitPart) (k : R.maximalCompact × R.maximalCompact) :
    compactTranslateJetEvaluation c N k (P.chamberLogarithmicJets hP e hf c N (L H)) =
      f ((k.1 : G) * (P.splitPartExp H : G) * (k.2 : G)) := by
  let t : compactTranslateSpace R f := ⟨biTranslate (k.1 : G) (k.2 : G) f,
    biTranslate_mem_compactTranslateSpace f k (mem_compactTranslateSpace f)⟩
  let he := compactTranslateEvaluation (R := R) f (P.splitPartExp H : G)
  have h := congrArg he (c.sum_repr t)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  simpa only [compactTranslateJetEvaluation, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, chamberLogarithmicJets,
    chamberSplitJet_zero, LinearEquiv.symm_apply_apply, smul_eq_mul, he,
    compactTranslateEvaluation_apply, t, biTranslate_apply] using h

private theorem coordinateWeight_simpleRootShift (n : Δ → ℕ) :
    CoefficientExpansion.coordinateWeight (L).toLinearMap (Sum.elim 0 (fun j => (n j : ℂ))) =
      -ComplexDual.ofReal P (∑ j, n j • (j : Module.Dual ℝ P.splitPart)) := by
  apply DFunLike.ext
  intro H
  change CoefficientExpansion.coordinateWeight (L).toLinearMap _ H =
    -(((∑ j, n j • (j : Module.Dual ℝ P.splitPart)) : Module.Dual ℝ P.splitPart) H : ℂ)
  simp only [CoefficientExpansion.coordinateWeight_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, LinearEquiv.coe_coe,
    P.chamberLogarithmicCoordinates_inr, Complex.ofReal_neg, mul_neg, ← Finset.sum_neg_distrib,
    LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul ℝ, LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_natCast]

/-- A smooth centre-finite, `K`-bifinite function has an absolutely convergent normalized
expansion on the open minimal chamber, with finitely many leading exponents. -/
theorem exists_chamberCoefficientExpansion (hP : P.IsMinimal) (hR : R.IsInnerType)
    (hz : IsEnvelopingCenterFiniteFunction R f) (hK : IsKBifiniteFunction R f) :
    ∃ E : CoefficientExpansion P (R.maximalCompact × R.maximalCompact),
      E.IsChamberExpansion f ∧ E.HasFiniteLeadingExponents := by
  classical
  have hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f := by
    obtain ⟨V, d, w, hw, hs, hd, hc⟩ := hz
    exact hw ▸ hs w
  let : FiniteDimensional ℂ (compactTranslateSpace R f) := hK
  let I := ULift.{u} (Fin (Module.finrank ℝ P.centralSplitRange))
  let J := ULift.{u} (Fin (Module.finrank ℂ (compactTranslateSpace R f)))
  let e : Module.Basis I ℝ P.centralSplitRange :=
    (Module.finBasis ℝ P.centralSplitRange).reindex Equiv.ulift.symm
  let c : Module.Basis J ℂ (compactTranslateSpace R f) :=
    (Module.finBasis ℂ (compactTranslateSpace R f)).reindex Equiv.ulift.symm
  obtain ⟨N, A, hA, F, hF, hreal⟩ := P.exists_holomorphic_chamberLogarithmicJets hP e hf c hR hz
  have hs := hasAbsoluteLogarithmicSliceSeries_of_solution A (0 : Δ → ℝ)
    (fun _ => le_rfl) (fun j => (hA (Sum.inr j)).continuousOn.mono (by
      intro z hz
      exact (pi_norm_lt_iff zero_lt_one).mpr (by simpa [logarithmicPolydisc] using hz))) hF
  obtain ⟨E, hE, B, hB, hcover⟩ := CoefficientExpansion.exists_of_absoluteLogarithmicSliceSeries
    (P.chamberLogarithmicCoordinates hP e) (compactTranslateJetEvaluation c N) (0 : Δ → ℝ) hs
  refine ⟨E, ?_, CoefficientExpansion.hasFiniteLeadingExponents_of_rootShifts P E B hB ?_⟩
  · intro H hH k
    let coords := P.chamberLogarithmicCoordinates hP e
    have hl := (P.mem_openPositiveChamber_iff_chamberLogarithmicCoordinates hP e H).mp hH
    have h := hE H hl k
    change Summable (fun ν => ‖E.term ν k H‖) ∧
      HasSum (fun ν => E.term ν k H) (compactTranslateJetEvaluation c N k
        (F (realCoordinateInclusion (coords H)))) at h
    rw [hreal (coords H) hl, P.compactTranslateJetEvaluation_chamberLogarithmicJets hP e hf c N H k]
      at h
    exact h
  · intro ν hν
    obtain ⟨μ, hμ, n, heq⟩ := hcover ν hν
    refine ⟨μ, hμ, ∑ j, n j • (j : Module.Dual ℝ P.splitPart), ?_, ?_⟩
    · exact AddSubmonoid.sum_mem _ fun j _ =>
        nsmul_mem (AddSubmonoid.subset_closure j.property.1) _
    · rw [heq, P.coordinateWeight_simpleRootShift hP e, sub_eq_add_neg]

end Langlands.RealReductive.ParabolicPair
