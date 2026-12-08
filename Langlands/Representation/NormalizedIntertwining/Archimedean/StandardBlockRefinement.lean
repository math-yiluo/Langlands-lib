import Langlands.Representation.Classification.SegmentProductConcatenation
import Langlands.Representation.NormalizedIntertwining.Archimedean.StandardInductionBlock

/-! # The standard module of a flattened family of standard blocks -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.Geometric
  Langlands.LocalFactor.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- In block order, concatenate the lists twisted by their respective exponents. -/
abbrev twistedParameterUnion {A : Type} {c : ℕ} (twist : ℝ → A → A)
    (ds : Fin c → List A) (v : Fin c → ℝ) : List A :=
  (List.ofFn fun i => (ds i).map (twist (v i))).flatten

private theorem realRank_flatten (dss : List (List RealBlock)) :
    realRank dss.flatten = (dss.map realRank).sum := by
  induction dss with
  | nil => rfl
  | cons ds dss ih =>
    simp only [List.flatten_cons, RealLeviSlices.realRank_append, ih, List.map_cons, List.sum_cons]

variable {n : ℕ} {B : BlockShape n}

/-- The real union has the total rank of the coarse Levi. -/
theorem realRank_twistedParameterUnion (ds : Fin B.length → List RealBlock)
    (hr : ∀ i, realRank (ds i) = B.size i) (v : Fin B.length → ℝ) :
    realRank (twistedParameterUnion RealLeviSlices.twistBlock ds v) = n := by
  rw [twistedParameterUnion, realRank_flatten, List.map_ofFn, List.sum_ofFn]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans B.sum_eq
  exact (RealLeviSlices.realRank_twist (v i) (ds i)).trans (hr i)

/-- Positive weights of the induced real blocks are preserved in the twisted union. -/
theorem weight_pos_of_mem_twistedParameterUnion (ds : Fin B.length → List RealBlock)
    (hw : ∀ i d, RealBlock.induced d ∈ ds i → 0 < d.weight)
    (v : Fin B.length → ℝ) (d : ComplexCharacterData)
    (hd : RealBlock.induced d ∈ twistedParameterUnion RealLeviSlices.twistBlock ds v) :
    0 < d.weight := by
  obtain ⟨xs, hxs, hd⟩ := List.mem_flatten.mp hd
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hxs
  obtain ⟨x, hx, ht⟩ := List.mem_map.mp hd
  cases x with
  | character x => simp [RealLeviSlices.twistBlock] at ht
  | induced x =>
    rw [← RealBlock.induced.inj ht, characterOfParams_weight]
    exact hw i x hx

/-- The complex union has the total rank of the coarse Levi. -/
theorem length_twistedParameterUnion {A : Type} (twist : ℝ → A → A)
    (ds : Fin B.length → List A) (hr : ∀ i, (ds i).length = B.size i)
    (v : Fin B.length → ℝ) : (twistedParameterUnion twist ds v).length = n := by
  rw [twistedParameterUnion, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans B.sum_eq
  exact (List.length_map _).trans (hr i)

/-- Inducing the flattened real singleton blocks gives the standard module of the twisted
union. -/
theorem exists_realRefinedStandardEquiv (ds : Fin B.length → List RealBlock)
    (hr : ∀ i, realRank (ds i) = B.size i)
    (hw : ∀ i d, RealBlock.induced d ∈ ds i → 0 < d.weight)
    (v : Fin B.length → ℝ) :
    let C : BlockRefinement B := fun i => realStandardShape (ds i) (hr i)
    let e := B.flattenBlockEquiv C
    let δ : Blocks ℝ (B.flatten C) :=
      fun k => realStandardFactors (ds (e.symm k).1) (hr (e.symm k).1) (e.symm k).2
    let s : Fin (B.flatten C).length → ℂ := fun k => (v (e.symm k).1 : ℂ)
    let es := twistedParameterUnion RealLeviSlices.twistBlock ds v
    ∃ E : (realStandardBlock n es).KFinite ≃ₗ[ℂ] inducedKFinite δ s,
      E.toLinearMap ∈ HarishChandraPair.coefficientIntertwiners (realStandardRep n es)
        (realStandardLie n es) (inducedRep δ s) (inducedLie δ s) := by
  intro C e δ s es
  let x (k : Fin (B.flatten C).length) := (ds (e.symm k).1).get (e.symm k).2
  have hsing (k : Fin (B.flatten C).length) := realStandardFactor_parameter (x k)
    (fun d hd => hw (e.symm k).1 d
      ((List.mem_singleton.mp hd).symm ▸ List.get_mem (ds (e.symm k).1) (e.symm k).2))
  have hlist : es = LeviTensor.realTwistedList x s := by
    symm
    change (List.ofFn fun k : Fin (B.flatten C).length =>
      RealLeviSlices.twistBlock (v (e.symm k).1) (x k)) = _
    calc
      _ = (List.ofFn fun i => List.ofFn fun j : Fin (ds i).length =>
            RealLeviSlices.twistBlock (v i) ((ds i).get j)).flatten :=
        Langlands.FiniteConcatenation.ofFn_finSigmaFinEquiv
          (fun i => (ds i).length) (fun i j => RealLeviSlices.twistBlock (v i) ((ds i).get j))
      _ = es := by
        apply congrArg List.flatten
        apply congrArg List.ofFn
        funext i
        simpa only [List.map_ofFn, Function.comp_def] using
          congrArg (List.map (RealLeviSlices.twistBlock (v i))) (List.ofFn_get (ds i))
  exact LeviTensor.exists_realInducedEquiv δ s x
    (fun k => (hsing k).1) (fun k => (hsing k).2) es hlist

/-- Inducing the flattened complex singleton blocks gives the standard module of the
twisted union. -/
theorem exists_complexRefinedStandardEquiv (ds : Fin B.length → List ComplexCharacterData)
    (hr : ∀ i, (ds i).length = B.size i) (v : Fin B.length → ℝ) :
    let C : BlockRefinement B := fun i => complexStandardShape (ds i) (hr i)
    let e := B.flattenBlockEquiv C
    let δ : Blocks ℂ (B.flatten C) :=
      fun k => complexStandardFactors (ds (e.symm k).1) (hr (e.symm k).1) (e.symm k).2
    let s : Fin (B.flatten C).length → ℂ := fun k => (v (e.symm k).1 : ℂ)
    let es := twistedParameterUnion (fun v x => characterOfParams x.weight (x.exponent + v)) ds v
    ∃ E : (complexStandardModuleBlock n es).KFinite ≃ₗ[ℂ] inducedKFinite δ s,
      E.toLinearMap ∈ HarishChandraPair.coefficientIntertwiners (complexStandardRep n es)
        (complexStandardLie n es) (inducedRep δ s) (inducedLie δ s) := by
  intro C e δ s es
  let x (k : Fin (B.flatten C).length) := (ds (e.symm k).1).get (e.symm k).2
  have hlist : es = LeviTensor.complexTwistedList x s := by
    symm
    change (List.ofFn fun k : Fin (B.flatten C).length =>
      characterOfParams (x k).weight ((x k).exponent + (v (e.symm k).1 : ℂ))) = _
    calc
      _ = (List.ofFn fun i => List.ofFn fun j : Fin (ds i).length =>
            characterOfParams ((ds i).get j).weight (((ds i).get j).exponent + v i)).flatten :=
        Langlands.FiniteConcatenation.ofFn_finSigmaFinEquiv (fun i => (ds i).length)
          (fun i j => characterOfParams ((ds i).get j).weight (((ds i).get j).exponent + v i))
      _ = es := by
        apply congrArg List.flatten
        apply congrArg List.ofFn
        funext i
        simpa only [List.map_ofFn, Function.comp_def] using
          congrArg (List.map fun d : ComplexCharacterData =>
            characterOfParams d.weight (d.exponent + v i)) (List.ofFn_get (ds i))
  exact LeviTensor.exists_complexInducedEquiv δ s x
    (fun k => isIrreducibleAdmissible_complexStandardBlock_singleton (x k))
    (fun k => isComplexLanglandsParameter_complexStandardBlock_singleton (x k)) es hlist

end Langlands.NormalizedIntertwining.Archimedean
