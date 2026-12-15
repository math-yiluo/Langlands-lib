import Langlands.Covering.KazhdanPatterson.KPFixedCentreSupportedMoment

/-! # Grouping a central trace word by place -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter NumberField IsDedekindDomain Langlands.Global Langlands.Analysis Langlands.Analysis.OperatorIdeals
open NormalizedTwoCocycle.Extension (inl projection)
attribute [local instance] trivialCoefficientAction

section Words
variable {W I : Type} [DecidableEq W]

/-- Keep the letters at one place, in their original order. -/
def kpWordAt (v : W) : List (W × I × Bool) → List (I × Bool)
  | [] => []
  | t :: l => if v = t.1 then t.2 :: kpWordAt v l else kpWordAt v l

/-- A family of standard scalars evaluated at a letter with an adjoint flag. -/
def kpWordLetter (s : W → I → ℂ) (t : W × I × Bool) : ℂ :=
  if t.2.2 then starRingEnd ℂ (s t.1 t.2.1) else s t.1 t.2.1

/-- The product over the letters of a global word can be evaluated place by place. -/
theorem kpCornerWord_prod (s : W → I → ℂ) (l : List (W × I × Bool))
    (S : Finset W) (hS : ∀ t ∈ l, t.1 ∈ S) :
    (∏ v ∈ S, kpCornerWord (s v) (kpWordAt v l)) = (l.map (kpWordLetter s)).prod := by
  induction l with
  | nil => simp [kpWordAt, kpCornerWord]
  | cons t l ih =>
    have h (v : W) : kpCornerWord (s v) (kpWordAt v (t :: l)) =
        (if v = t.1 then kpWordLetter s t else 1) * kpCornerWord (s v) (kpWordAt v l) := by
      by_cases hv : v = t.1
      · subst v
        rw [kpWordAt, ite_eq_left rfl, ite_eq_left rfl]
        rfl
      · rw [kpWordAt, ite_eq_right hv, ite_eq_right hv, one_mul]
    simp_rw [h]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ite_eq_left (hS t (by simp)),
      ih (fun x hx => hS x (List.mem_cons_of_mem _ hx)),List.map_cons,List.prod_cons]

end Words

section General
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  {σ : RationalGL K r →* D.cocycle.Extension}
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.Hecke.HeckeAlgebra
open Langlands.TraceFormula.RestrictedTensor
open scoped Classical
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun i => NormalizedTwoCocycle.Extension (D.localCocycle i)
variable [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]
variable {C : Set (Submodule ℂ (Lp ℂ 2 ν))}
  [Finite A]
  (hr : r ≠ 0) (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) (hA : ∀ a : A, a ^ n = 1)
variable [IsTopologicalGroup (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [T2Space (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [LocallyCompactSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [SecondCountableTopology (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [MeasurableSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [BorelSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  {Γ : Subgroup (D.cocycle.Extension ⧸ kpSplitCentreLift D)}
  {t : KPTraceCentralTest Γ} {dg : Measure (D.cocycle.Extension ⧸ kpSplitCentreLift D)}
  {F : ∀ i, (D.localCocycle i).Extension → ℂ}
variable [IsFiniteMeasure ν] [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf
    (Subgroup.center (D.cocycle.Extension ⧸ kpSplitCentreLift D)))]
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  {w : C → ℂ}
  {F' : ∀ i, (D.localCocycle i).Extension → ℂ}

include hr hOpen hπ hA hσ
/-- Insert the grouped local words at distinct coordinates. A trace sum for
these changed factors yields the moment of the original global word. -/
theorem HasKPSectorWeights.wordMoment (hw : HasKPSectorWeights hν C t dg F w)
    {W I : Type} [DecidableEq W] (e : W ↪ V) (s : C → W → I → ℂ) (l : List (W × I × Bool))
    (S : Finset W) (hS : ∀ t ∈ l, t.1 ∈ S) (hoff : ∀ i ∉ S.map e, F' i = F i)
    (hon : ∀ j : C, ∀ v ∈ S, IsKPSupportedReplacement hν j.val (e v) (F (e v)) (F' (e v))
      (kpCornerWord (s j v) (kpWordAt v l)))
    {w' : C → ℂ} (hw' : HasKPSectorWeights hν C t dg F' w') {a : ℂ} (ha : HasSum w' a) :
    HasSum (fun j => w j * (l.map (kpWordLetter (s j))).prod) a := by
  let c (j : C) := Function.extend e (fun v => kpCornerWord (s j v) (kpWordAt v l)) (fun _ => 1)
  have he (j : C) (v : W) : c j (e v) = kpCornerWord (s j v) (kpWordAt v l) :=
    e.injective.extend_apply _ _ _
  have hrp (j : C) (i : V) (hi : i ∈ S.map e) :
      IsKPSupportedReplacement hν j.val i (F i) (F' i) (c j i) := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hi
    rw [he]
    exact hon j v hv
  refine (hw.supportedMoment hr hOpen hπ hA hσ (S.map e) c hoff hrp hw' ha).congr_fun ?_
  intro j
  rw [Finset.prod_map, mul_comm, ← kpCornerWord_prod (s j) l S hS]
  exact congrArg (· * w j) (Finset.prod_congr rfl (fun v _ => (he j v).symm))

end General
end Langlands.KazhdanPatterson
