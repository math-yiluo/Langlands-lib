import Langlands.Covering.KazhdanPatterson.KPIntertwiningRationalityProof
import Langlands.Covering.KazhdanPatterson.KPWeylCocycleReduction
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceUnramifiedHeight

/-! # Holomorphy of the regularized local scalar continuations -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutation)
open GeneralLinear.Iwasawa (diagonalUnits IsUniformizingElement)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Global _root_.MeasureTheory Plancherel
open GlobalClassFieldTheory.Reciprocity

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u v

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V] {r : ℕ}

private theorem differentiable_finiteLaurentEvaluation {z : V → Fin r → ℂˣ}
    (hz : ∀ i, Differentiable ℂ (fun ν => (z ν i : ℂ)))
    (p : AddMonoidAlgebra ℂ (Fin r → ℤ)) :
    Differentiable ℂ (fun ν => finiteLaurentEvaluation (z ν) p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simpa only [map_zero] using (differentiable_const (c := (0 : ℂ)))
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | single m a =>
    simp only [finiteLaurentEvaluation_single, Units.val_zpow_eq_zpow_val]
    have hprod (S : Finset (Fin r)) :
        Differentiable ℂ (fun ν => ∏ i ∈ S, (z ν i : ℂ) ^ m i) := by
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using (differentiable_const (c := (1 : ℂ)))
      | insert i S hi ih =>
        simp only [Finset.prod_insert hi]
        exact ((hz i).zpow (Or.inl fun ν => (z ν i).ne_zero)).mul ih
    exact (differentiable_const a).mul (hprod Finset.univ)

/-- The finite height parameters are holomorphic as complex-valued functions. -/
theorem differentiable_kpFiniteHeightParameter {K : Type u} [Field K] [NumberField K]
    (q : FinitePlace K) :
    Differentiable ℂ (fun z => (kpFiniteHeightParameter q z : ℂ)) := by
  unfold kpFiniteHeightParameter
  change Differentiable ℂ (fun z : ℂ => Complex.exp (_ * z))
  fun_prop

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (μ : @Measure F (borel F))

/-- The Laurent continuation of local standard integrals gives the normalized Haar families. -/
theorem kpRegularizedFamiliesExist :
    KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μ :=
  fun P w g hg m hm => kpIntertwiningRationalityAtCover hn H c hA hσ P w g hg ϖ hϖ m hm.1

variable {hϖ hn H c hA hσ μ}
  (hμ : letI : MeasurableSpace F := borel F; μ.IsAddHaarMeasure)
  (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μ)
  (P : KPPrincipalSeriesCharacter σ D ε) {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
  (hg : projection σ g = permutation (s + 1) F w)

/-- Regularized scalar evaluations on a fixed flat section are holomorphic along any
holomorphic tuple of unramified parameters. -/
def KPCanonicalFlatScalarContinuationStatement : Prop :=
  letI := D.topology
  ∀ (f : (P.principalSeries hn).obj) (z : V → Fin (s + 1) → ℂˣ),
    (∀ i, Differentiable ℂ (fun ν => (z ν i : ℂ))) →
    ∀ x : σ.Extension, Differentiable ℂ (fun ν =>
      let u := P.unramifiedSectionEquiv hϖ hn (z ν) f
      let Q := KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P (z ν)
      kpCanonicalScalarFamily hϖ hn H c hA hσ μ hμ hex P hg (z ν) (Q.scalarValue hn u) x)

theorem kpCanonicalFlatScalarContinuation :
    KPCanonicalFlatScalarContinuationStatement (V := V) hμ hex P hg := by
  let : TopologicalSpace σ.Extension := D.topology
  intro f z hz x
  obtain ⟨m, R, hm, hR⟩ := hex.exists hμ P hg
  obtain ⟨p, hp⟩ := hR.1 f x
  have he (ν : V) :
      let Q := KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P (z ν)
      kpCanonicalScalarFamily hϖ hn H c hA hσ μ hμ hex P hg (z ν)
          (Q.scalarValue hn (P.unramifiedSectionEquiv hϖ hn (z ν) f)) x =
        finiteLaurentEvaluation (z ν) p :=
    (congrFun (kpCanonicalScalarFamily_scalarValue hex P hg hm hR (z ν)
      (P.unramifiedSectionEquiv hϖ hn (z ν) f)) x).trans (hp (z ν))
  simpa only [he] using differentiable_finiteLaurentEvaluation hz p

end Local

end Langlands.KazhdanPatterson
