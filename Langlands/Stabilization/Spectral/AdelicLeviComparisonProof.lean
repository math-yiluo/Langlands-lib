import Langlands.Stabilization.Spectral.AdelicLeviComparison
import Langlands.Stabilization.Spectral.AdelicWeightedTransferProof
import Langlands.Stabilization.Spectral.AdelicDiscreteDecompositionProof

/-! # Finite evaluation of weighted characters on the discrete projections -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} D K ram I} {V : Finset (FinitePlace F)}

local notation "Inf" => CanonicalInfinitesimalCharacter F G D.smooth

namespace LeviCharacter

variable (W : LeviCharacter S V) {A : Set I}

private def restrict (hA : A.Finite) (hn : ∀ i ∈ A, W.value i ≠ 0) : LeviEvaluation S V where
  types := W.types
  active := hA.toFinset
  visible i hi := W.visible i (hn i (hA.mem_toFinset.mp hi))
  Λ := W.Λ
  Q := W.Q
  measures := W.measures
  r := W.r
  localValue := W.localValue
  convergence i _ := W.convergence i

private theorem restrict_eq (hA : A.Finite) (hn : ∀ i ∈ A, W.value i ≠ 0)
    (a : I → ℂ) (ha : W.active a ⊆ A) : W.eval a = (W.restrict hA hn).eval a := by
  have hr : (W.restrict hA hn).eval a = ∑ i ∈ hA.toFinset, W.value i * a i := by
    simp [LeviEvaluation.eval, LinearMap.sum_apply, restrict, value]
    rfl
  rw [hr]
  apply tsum_eq_sum (s := hA.toFinset)
  intro i hi
  by_cases h : W.value i = 0
  · exact mul_eq_zero_of_left h _
  exact mul_eq_zero_of_right _ (Classical.byContradiction fun hz =>
    hi (hA.mem_toFinset.mpr (ha ⟨h, hz⟩)))

private theorem summable {a : I → ℂ} (h : (W.active a).Finite) :
    Summable fun i => W.value i * a i := by
  apply summable_of_hasFiniteSupport
  apply h.subset
  intro i hi
  exact ⟨fun e => hi (mul_eq_zero_of_left e _), fun e => hi (mul_eq_zero_of_right _ e)⟩

theorem eval_sub {a b : I → ℂ} (ha : (W.active a).Finite) (hb : (W.active b).Finite) :
    W.eval (a - b) = W.eval a - W.eval b := by
  simp only [eval, Pi.sub_apply, mul_sub]
  exact (W.summable ha).tsum_sub (W.summable hb)

variable [IsAffineHom G.X.hom] {N : AdelicSpectralNorms D}
  {B : AdelicEndoscopicFamily.{v,w,v',w',u} S}

theorem finite_part {d : I → ℂ} (hd : S.IsSemiFinite N d) (hV : ram ⊆ V)
    (ν : Inf) (c : K.Character V) : (W.active (S.part d V ν c)).Finite := by
  exact (hd.finite_at_label V hV ν c W.types).subset fun i hi => ⟨hi.2, W.visible i hi.1⟩

set_option maxHeartbeats 1200000 in
/-- All matching rows use only a finite set of target coordinates on this test. -/
theorem finite_transferred (h : B.Inputs N) (hV : ram ⊆ V) (ν : Inf) (c : K.Character V) :
    (W.transferred B ν c).Finite := by
  have hf := (B.E V).finite_toSet.biUnion fun j hj =>
    ((h.each j).bounds.finite_incidence (h.each j).induction.1
      (Finset.union_subset hV ((B.level V hV j).mp hj)) ν W.types).image Prod.snd
  apply hf.subset
  rintro i ⟨j, hj, p, hm, hw, hi⟩
  apply Set.mem_iUnion₂.mpr
  have hr := ((h.each j).bounds.labels V (Finset.union_subset hV ((B.level V hV j).mp hj))
    p.1 p.2 i hi).1
  obtain ⟨ψ, hψ, _⟩ := hm.1
  have hu := ((B.source j).rows.center.existsUnique_iff p.1).mpr ⟨ψ, hψ⟩
  exact ⟨j, hj, (p, i), ⟨hu.unique hr hm.1, hi, W.visible i hw⟩, rfl⟩

set_option maxHeartbeats 1400000 in
private theorem evaluate (h : B.Inputs N) (hV : ram ⊆ V) (ν : Inf) (c : K.Character V)
    (e : ∀ j, (B.source j).Pair V → ℂ) (he : W.Compares B ν c e)
    (ht : (W.transferred B ν c).Finite) (hb : (W.active (B.atPair V ν c)).Finite) :
    (∀ j ∈ B.E V, (Function.support ((B.source j).restrictValues ν c (e j))).Finite) ∧
    B.weightedEndoscopic ν c e = W.eval (B.atPair V ν c) := by
  have hn : ∀ i ∈ W.transferred B ν c ∪ W.active (B.atPair V ν c), W.value i ≠ 0 := by
    rintro i (⟨j, hj, p, hp, hi⟩ | hi) <;> exact hi.1
  let L := W.restrict (ht.union hb) hn
  have hl : B.WeightedComparison ν c L e := by
    intro j hj p hp
    rw [he j hj p hp]
    exact W.restrict_eq _ hn _ fun _ hi => Or.inl ⟨j, hj, p, hp, hi⟩
  have hs := adelicWeightedTransfer B N h V hV ν c L e hl
  exact ⟨fun j hj => (hs.1 j hj).1, hs.2.trans
    (W.restrict_eq _ hn _ Set.subset_union_right).symm⟩

end LeviCharacter

set_option maxHeartbeats 1300000 in
/-- Evaluate the two subtraction formulas using the same projected coefficients. -/
theorem adelicLeviComparison : AdelicLeviComparisonStatement.{v,w,v',w',u} := by
  intro F _ _ G _ _ _ D K ram I S B N d h hd V hV ν c W e he
  have hdec := adelicDiscreteDecomposition B N h
  have hf := W.finite_part hd hV ν c
  have ht := W.finite_transferred h hV ν c
  have hb := W.finite_part hdec.1 hV ν c
  rw [(hdec.2.2.1 V hV).1 ν c] at hb
  obtain ⟨hs, hw⟩ := W.evaluate h hV ν c e he ht hb
  refine ⟨hf, ht, hb, hs, hw, ?_, fun hpair => by rw [hw, hpair]⟩
  intro A hproper
  have hstable := hdec.2.2.2 A d (S.trace d) hproper hd rfl
  refine ⟨W.finite_part hstable.1 hV ν c, ?_⟩
  rw [(hstable.2.2 V hV).1 ν c, W.eval_sub hf hb, hw]

end Langlands.Stabilization.Spectral
