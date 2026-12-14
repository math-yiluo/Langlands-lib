import Langlands.Covering.KazhdanPatterson.KPLocalSphericalParameter
import Langlands.Covering.KazhdanPatterson.KPDiscreteHeckeTrace
import Langlands.Covering.KazhdanPatterson.KPTraceIsotypic

/-! # The covering discrete trace for every finite word of spherical tests -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure Correspondence Langlands.Unramified Langlands.Global
open Langlands.Analysis Langlands.Analysis.OperatorIdeals

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]

variable {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)

local notation "H" => Lp ℂ 2 ν
local notation "π" => kpL2RightAction ν hν

variable {W : Type} {G : W → Type} [∀ w, Group (G w)] [∀ w, TopologicalSpace (G w)]
  [∀ w, IsTopologicalGroup (G w)] [∀ w, MeasurableSpace (G w)] [∀ w, BorelSpace (G w)]
  [∀ w, SecondCountableTopology (G w)] (μ : ∀ w, Measure (G w)) [∀ w, (μ w).IsHaarMeasure]
  (j : ∀ w, G w →* D.cocycle.Extension)
  (hc : ∀ w x, Continuous fun g => kpL2RightAction ν hν (j w g) x)
  (U : ∀ w, OpenSubgroup (G w)) (hU : ∀ w, IsCompact (U w : Set (G w)))
  {ε : A →* ℂˣ} {B : Set (Submodule ℂ (Lp ℂ 2 ν))}

section Support

omit [∀ w, IsTopologicalGroup (G w)] [∀ w, MeasurableSpace (G w)] [∀ w, BorelSpace (G w)]
  [∀ w, SecondCountableTopology (G w)] in
/-- A nonzero compression trace detects a common fixed vector at every level
fixing the range, even for an infinite family of subgroups. -/
theorem kpDiscreteTraceWeight_fixed
    (hB : ∀ X ∈ B, IsIrreducibleSubrepresentation π X) {T : H →L[ℂ] H}
    (hg : ∀ x, T x ∈ kpGenuineL2 ν hν ε) (hfix : ∀ w g, g ∈ U w → ∀ x, π (j w g) (T x) = T x)
    {X : Submodule ℂ H} (hn : kpDiscreteTraceWeight B T X ≠ 0) :
    ∃ x ∈ X, x ≠ 0 ∧ ∀ w g, g ∈ U w → π (j w g) x = x := by
  obtain ⟨hx, -⟩ := kpDiscreteTraceWeight_support hB hg hn
  have : CompleteSpace X := (hB X hx).1.completeSpace_coe
  have hex : ∃ x : X, X.starProjection (T x) ≠ 0 := by
    by_contra! h
    have he : X.orthogonalProjectionOnto ∘L T ∘L X.subtypeL = 0 := by
      ext1 x
      exact Subtype.ext (h x)
    apply hn
    rw [kpDiscreteTraceWeight_eq hB T hx, he, operatorTrace_zero]
  obtain ⟨x, h⟩ := hex
  refine ⟨_, X.starProjection_apply_mem _, h, fun w g h' => ?_⟩
  rw [← starProjection_map_comm π (fun a y => (kpL2RightTranslate ν hν a).norm_map y)
    (hB X hx).2.2.1, hfix w g h']

end Support

variable [∀ w, T2Space (G w)] [∀ w, LocallyCompactSpace (G w)]
  [∀ w, TotallyDisconnectedSpace (G w)] [∀ w, IsInvInvariant (μ w)]
  {p : W → ℕ} [∀ w, Fact (p w).Prime] (E : ∀ w, PadicField.{0} (p w)) {m : ℕ}
  (f : ∀ w, Fin (m + 2) → Hecke.HeckeAlgebra.Corner (μ w) (U w) (hU w))
  (h0 : ∀ w, f w 0 = 1) (hl : ∀ w, IsUnit (f w (Fin.last (m + 1))))

local notation "L" => W × Fin (m + 2) × Bool

/-- The product of operators for a word of standard tests and adjoints. -/
def kpDiscreteWordOperator (l : List L) : H →L[ℂ] H :=
  kpHeckeProduct (W := L) (G := fun t => G t.1) hν (fun t => μ t.1)
    (fun t => j t.1) (fun t => hc t.1) (fun t => U t.1) (fun t => hU t.1)
    (fun t => if t.2.2 then star (f t.1 t.2.1) else f t.1 t.2.1) l

/-- The scalar associated to a letter, using the parameter on the subspace. -/
def kpDiscreteWordScalar (X : Submodule ℂ H) (t : L) : ℂ :=
  let s := kpLocalSphericalParameter hν (μ t.1) (j t.1) (hc t.1) (U t.1) (hU t.1) (E t.1) (f t.1) X
  let a := standardHeckeScalar (E t.1) s t.2.1
  if t.2.2 then starRingEnd ℂ a else a

local notation "z" => kpDiscreteWordScalar hν μ j hc U hU E f

include h0 hl in
/-- Uniform bounds on the support and absolute convergence to the operator
trace for every word with the same coefficients and parameters. -/
theorem kpDiscreteWordTrace
    (hB : ∀ X ∈ B, IsIrreducibleSubrepresentation π X)
    (ho : B.Pairwise (fun X Y => X ⟂ Y)) (hd : (sSup B).topologicalClosure = discretePart π)
    {T : H →L[ℂ] H} (hT : IsTraceClass T) (hr : ∀ x, T x ∈ discretePart π)
    (hg : ∀ x, T x ∈ kpGenuineL2 ν hν ε) (hfix : ∀ w g, g ∈ U w → ∀ x, π (j w g) (T x) = T x)
    (hm : ∀ X ∈ B, IsKPDiscreteAutomorphicRepresentation ν hν ε X →
      ∀ w, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (τ : Representation ℂ (G w) V),
        IsAdmissible τ ∧ τ.IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν τ (j w) X ∧
          (fixedVectors τ (U w).toSubgroup ≠ ⊥ → Module.finrank ℂ (fixedVectors τ (U w).toSubgroup) = 1)) :
    (∀ X, kpDiscreteTraceWeight B T X ≠ 0 → ∀ w i,
      ‖z X (w, i, false)‖ ≤ ∫ g, ‖f w i g‖ ∂μ w) ∧
    ∀ l : List L, HasSum (fun X => kpDiscreteTraceWeight B T X * (l.map (z X)).prod)
      (operatorTrace (kpDiscreteWordOperator hν μ j hc U hU f l ∘L T)) := by
  constructor
  · intro X hn w i
    obtain ⟨hx, hX⟩ := kpDiscreteTraceWeight_support hB hg hn
    obtain ⟨v, hv, hv0, hvf⟩ := kpDiscreteTraceWeight_fixed hν j U hB hg hfix hn
    obtain ⟨V, _, _, τ, ha, hi, his, hline⟩ := hm X hx hX w
    have hne := IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot hν (μ w) (j w) (hc w)
      (U w) (hU w) X τ his ⟨v, hv, hv0, hvf w⟩ ha.1
    exact (kpLocalSphericalParameter_letters hν (μ w) (j w) (hc w) (U w) (hU w) (E w) (f w)
      X τ ha (hline hne) (h0 w) (hl w) his ⟨v, hv, hv0, hvf w⟩
      (genuine_of_kpIsotypic hX.1 hi his).1 i).1
  · intro l
    refine hasSum_kpDiscreteTraceWeight_mul_heckeProduct (W := L) (G := fun t => G t.1)
      hν (fun t => μ t.1) (fun t => j t.1) (fun t => hc t.1) (fun t => U t.1) (fun t => hU t.1)
      (fun t => if t.2.2 then star (f t.1 t.2.1) else f t.1 t.2.1)
      hB ho hd hT hr hg (fun t => hfix t.1) z ?_ l
    rintro X hx hX ⟨v, hv, hv0, hvf⟩ ⟨w, i, b⟩
    obtain ⟨V, _, _, τ, ha, hi, his, hline⟩ := hm X hx hX w
    have hne := IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot hν (μ w) (j w) (hc w)
      (U w) (hU w) X τ his ⟨v, hv, hv0, hvf (w, i, b)⟩ ha.1
    refine ⟨V, inferInstance, inferInstance, τ, ha.1, his, ?_⟩
    exact (kpLocalSphericalParameter_letters hν (μ w) (j w) (hc w) (U w) (hU w) (E w) (f w)
      X τ ha (hline hne) (h0 w) (hl w) his ⟨v, hv, hv0, hvf (w, i, b)⟩
      (genuine_of_kpIsotypic hX.1 hi his).1 i).2 b

end Langlands.KazhdanPatterson
