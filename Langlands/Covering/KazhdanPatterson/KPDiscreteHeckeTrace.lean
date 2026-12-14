import Langlands.Covering.KazhdanPatterson.KPDiscreteTraceSum
import Langlands.Covering.KazhdanPatterson.KPLocalHeckeOperator

/-! # The discrete trace with a finite product of spherical tests -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.HarmonicAnalysis

attribute [local instance] trivialCoefficientAction

private theorem prod_scalar {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : W → E →L[ℂ] E) (z : W → ℂ) (v : E) (h : ∀ w, Y w v = z w • v) (l : List W) :
    (l.map Y).prod v = (l.map z).prod • v := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons, List.prod_cons]
    change Y w ((l.map Y).prod v) = _
    rw [ih, map_smul, h, smul_smul, mul_comm]

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]

variable {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)

local notation "H" => Lp ℂ 2 ν
local notation "π" => kpL2RightAction ν hν

variable {W : Type*} {G : W → Type*} [∀ w, Group (G w)] [∀ w, TopologicalSpace (G w)]
  [∀ w, IsTopologicalGroup (G w)] [∀ w, MeasurableSpace (G w)] [∀ w, BorelSpace (G w)]
  [∀ w, SecondCountableTopology (G w)] (μ : ∀ w, Measure (G w)) [∀ w, (μ w).IsHaarMeasure]
  (j : ∀ w, G w →* D.cocycle.Extension)
  (hc : ∀ w x, Continuous fun g => kpL2RightAction ν hν (j w g) x)
  (U : ∀ w, OpenSubgroup (G w)) (hU : ∀ w, IsCompact (U w : Set (G w)))
  (f : ∀ w, Hecke.HeckeAlgebra.Corner (μ w) (U w) (hU w))

/-- The product in list order of the local test operators in the prescribed
compact-open corners. -/
def kpHeckeProduct (l : List W) : H →L[ℂ] H :=
  (l.map fun w => kpLocalHeckeOperator hν (μ w) (j w) (hc w)
    (Hecke.HeckeAlgebra.toTestFunction (μ w)
      (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra (μ w) (U w) (hU w) (f w)))).prod

local notation "P" => kpHeckeProduct hν μ j hc U hU f

theorem kpHeckeProduct_projection (l : List W) (X : Submodule ℂ H) [CompleteSpace X]
    (hX : ∀ g, ∀ x ∈ X, π g x ∈ X) (x : H) :
    X.starProjection (P l x) = P l (X.starProjection x) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    unfold kpHeckeProduct at *
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [kpLocalHeckeOperator_projection _ _ _ _ _ X hX, ih]

/-- Weighting the discrete trace by Hecke eigenvalues requires local smooth
models only on genuine summands admitting a common nonzero level vector. -/
theorem hasSum_kpDiscreteTraceWeight_mul_heckeProduct
    {ε : A →* ℂˣ} {B : Set (Submodule ℂ (Lp ℂ 2 ν))}
    (hB : ∀ X ∈ B, IsIrreducibleSubrepresentation π X)
    (ho : B.Pairwise (fun X Y => X ⟂ Y)) (hd : (sSup B).topologicalClosure = discretePart π)
    {T : H →L[ℂ] H} (hT : IsTraceClass T) (hr : ∀ x, T x ∈ discretePart π)
    (hg : ∀ x, T x ∈ kpGenuineL2 ν hν ε) (hfix : ∀ w g, g ∈ U w → ∀ x, π (j w g) (T x) = T x)
    (z : Submodule ℂ H → W → ℂ)
    (hz : ∀ X ∈ B, IsKPDiscreteAutomorphicRepresentation ν hν ε X →
      (∃ x ∈ X, x ≠ 0 ∧ ∀ w g, g ∈ U w → π (j w g) x = x) →
      ∀ w, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (τ : Representation ℂ (G w) V) (hτ : IsSmooth τ),
        IsKPL2RightTranslationIsotypic ν hν τ (j w) X ∧
          ∀ v, Hecke.cornerAction (μ w) τ hτ (U w) (hU w) (f w) v = z X w • v)
    (l : List W) :
    HasSum (fun X => kpDiscreteTraceWeight B T X * (l.map (z X)).prod)
      (operatorTrace (P l ∘L T)) := by
  have hd' : CompleteSpace (discretePart π) :=
    (sSup {V : Submodule ℂ H | IsIrreducibleSubrepresentation π V}).isClosed_topologicalClosure
      |>.completeSpace_coe
  have hr' : ∀ x, (P l ∘L T) x ∈ discretePart π := by
    intro x
    rw [ContinuousLinearMap.comp_apply, ← Submodule.starProjection_eq_self_iff,
      kpHeckeProduct_projection _ _ _ _ _ _ _ _ _ (discretePart_invariant π
        (fun g y => (kpL2RightTranslate ν hν g).norm_map y)),
      Submodule.starProjection_eq_self_iff.mpr (hr x)]
  refine (hasSum_kpDiscreteTraceWeight hB ho hd (isTraceClass_postcomp T (P l) hT) hr').congr_fun ?_
  intro X
  by_cases hx : X ∈ B
  · have : CompleteSpace X := (hB X hx).1.completeSpace_coe
    have hs : X.orthogonalProjectionOnto ∘L (P l ∘L T) ∘L X.subtypeL =
        (l.map (z X)).prod • (X.orthogonalProjectionOnto ∘L T ∘L X.subtypeL) := by
      ext1 x
      apply Subtype.ext
      change X.starProjection (P l (T x)) = (l.map (z X)).prod • X.starProjection (T x)
      rw [kpHeckeProduct_projection _ _ _ _ _ _ _ _ _ (hB X hx).2.2.1]
      by_cases he : X.starProjection (T x) = 0
      · rw [he, map_zero, smul_zero]
      have hgX : IsKPDiscreteAutomorphicRepresentation ν hν ε X := by
        by_contra hn
        exact he (congrArg Subtype.val (kpGenuineL2.projection_zero (hB X hx) hn (hg x)))
      have hv : ∀ w g, g ∈ U w → π (j w g) (X.starProjection (T x)) = X.starProjection (T x) := by
        intro w g h
        rw [← starProjection_map_comm π (fun a y => (kpL2RightTranslate ν hν a).norm_map y)
          (hB X hx).2.2.1, hfix w g h]
      refine prod_scalar _ _ _ ?_ l
      intro w
      obtain ⟨V, _, _, τ, hτ, hi, hsc⟩ := hz X hx hgX ⟨_, X.starProjection_apply_mem _, he, hv⟩ w
      exact IsKPL2RightTranslationIsotypic.heckeOperator_scalar hν (μ w) (j w) (hc w)
        (U w) (hU w) hi hτ (f w) (z X w) hsc (X.starProjection_apply_mem _) (hv w)
    rw [kpDiscreteTraceWeight_eq hB _ hx, kpDiscreteTraceWeight_eq hB _ hx, hs,
      operatorTrace_smul _ _ (isTraceClass_compression X T hT), mul_comm]
  · simp [kpDiscreteTraceWeight, hx]

end Langlands.KazhdanPatterson
