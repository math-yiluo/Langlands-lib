import Langlands.Endoscopy.LieGlobal.WeilProduct
import Langlands.Endoscopy.LieGlobal.PhaseFactorizationProof
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Global.Factors.HeckeLocalNontrivial
import Langlands.Global.CompletionPadic

/-! # The product formula by rational scaling and orthogonal sums -/

noncomputable section
open scoped Classical

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.HeckeFunctionalEquation
open Global.RankinSelbergGlobal.SchwartzBruhatProof HarmonicAnalysis Theta

universe u w

namespace WeilProduct

variable {k : Type u} [Field k] [NumberField k] (ψ : AddChar (Adeles k) ℂ)

private theorem standard_shift (hψ : IsStandardAdditiveCharacter k ψ) (d : k) (hd : d ≠ 0) :
    IsStandardAdditiveCharacter k (ψ.mulShift (diagonal k d)) := by
  refine ⟨hψ.1.comp (continuous_const.mul continuous_id), ?_, fun t => ?_, fun x => hψ.2.2.2 _⟩
  · intro h
    apply hψ.2.1
    refine AddChar.ext _ _ fun x => ?_
    have hx := DFunLike.congr_fun h (diagonal k d⁻¹ * x)
    rw [AddChar.mulShift_apply, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hd,
      map_one, one_mul, AddChar.one_apply] at hx
    exact hx
  · change ψ (diagonal k d * diagonal k t) = 1
    rw [← map_mul]
    exact hψ.2.2.1 _

private theorem shifted (d : k) (v : FinitePlace k) :
    localHalfPhase (ψ.mulShift (diagonal k d)) v =
      fun t : FiniteCompletion k v =>
        ψ (finiteAdditiveInclusion k v (algebraMap k (FiniteCompletion k v) d * t ^ 2 / 2)) := by
  funext t
  rw [localHalfPhase, AddChar.mulShift_apply, mul_comm (diagonal k d),
    finiteAdditiveInclusion_mul, finiteProjection_diagonal, map_inv₀, map_ofNat]
  congr 2
  ring

private theorem scalar [NumberField.IsTotallyComplex k] (hψ : IsStandardAdditiveCharacter k ψ)
    (d : k) (hd : d ≠ 0) :
    let q := localHalfPhase (ψ.mulShift (diagonal k d))
    (∀ v, IsCharacterOfSecondDegree (q v)) ∧
    ∃ S : Finset (FinitePlace k), (∀ v ∉ S, weilIndex (q v) = 1) ∧
      ∀ T : Finset (FinitePlace k), S ⊆ T → ∏ v ∈ T, weilIndex (q v) = 1 := by
  let _ := compactSpace_adeleQuotient k
  have h := standard_shift ψ hψ d hd
  obtain ⟨hq, S, hS, hT⟩ := phaseFactorization _ h
  exact ⟨hq, S, hS, fun T hST => (hT T hST).trans (finitePhase _ h).2.2.2⟩

variable {ι : Type w}

private theorem character_sum (a : ι → Adeles k) (s : Finset ι) :
    ψ (∑ i ∈ s, a i) = ∏ i ∈ s, ψ (a i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

private theorem orthogonal [Fintype ι] (d : ι → k) (v : FinitePlace k) :
    diagonalPhase ψ d v = fun x : ι → FiniteCompletion k v =>
      ∏ i, localHalfPhase (ψ.mulShift (diagonal k (d i))) v (x i) := by
  funext x
  rw [diagonalPhase, Finset.sum_div, map_sum, character_sum]
  exact Finset.prod_congr rfl fun i _ => (congrFun (shifted ψ (d i) v) (x i)).symm

private theorem exhaustion (v : FinitePlace k) : CompactOpenExhaustion (FiniteCompletion k v) := by
  let _ : ValuativeRel (FiniteCompletion k v) := (CompletionPadic.topologicalData v).valuativeRel
  let _ : IsNonarchimedeanLocalField (FiniteCompletion k v) :=
    (CompletionPadic.topologicalData v).localField
  exact compactOpenExhaustion_of_finiteDimensional (FiniteCompletion k v) (FiniteCompletion k v)

end WeilProduct

open WeilProduct

/-- The product of finite-place indices of a nonsingular rational diagonal pairing. -/
theorem weilProduct : WeilProductStatement.{u,w} := by
  intro k _ _ _ ψ hψ ι _ d hd
  let q := fun i => localHalfPhase (ψ.mulShift (diagonal k (d i)))
  have hi := fun i => scalar ψ hψ (d i) (hd i)
  have hv (v : FinitePlace k) : ∀ i, IsCharacterOfSecondDegree (q i v) := fun i => (hi i).1 v
  have hprod (v : FinitePlace k) :
      weilIndex (diagonalPhase ψ d v) = ∏ i, weilIndex (q i v) := by
    let _ : SecondCountableTopology (FiniteCompletion k v) :=
      finiteCompletion_secondCountableTopology k v
    let _ : LocallyCompactSpace (FiniteCompletion k v) :=
      (isCompact_adicCompletionIntegers k v).locallyCompactSpace_of_mem_nhds_of_addGroup
        ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers k).zero_mem)
    let _ := exhaustion v
    rw [orthogonal]
    exact weilIndex_pi (f := fun i => q i v) (hv v)
  constructor
  · intro v
    refine ⟨?_, (hprod v).trans ?_⟩
    · rw [orthogonal]
      exact IsCharacterOfSecondDegree.pi (f := fun i => q i v) (hv v)
    · exact Finset.prod_congr rfl fun i _ => congrArg weilIndex (shifted ψ (d i) v)
  · choose S hS hT using fun i => (hi i).2
    refine ⟨Finset.univ.biUnion S, fun v h => ?_, fun T h => ?_⟩
    · rw [hprod]
      exact Finset.prod_eq_one fun i hi' => hS i v fun hv' =>
        h (Finset.mem_biUnion.mpr ⟨i, hi', hv'⟩)
    · simp_rw [hprod]
      rw [Finset.prod_comm]
      exact Finset.prod_eq_one fun i hi' => hT i T fun v hv' =>
        h (Finset.mem_biUnion.mpr ⟨i, hi', hv'⟩)

end Langlands.Endoscopy.LieGlobal
