import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlagRoots
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootPosition
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive
import Langlands.Representation.RealReductive.ParabolicRootTrace

/-! # The opposite Whittaker character of a complete linear flag -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair

open Langlands.RealReductive Langlands.Shimura Langlands.LinearLieGroup SelfDualBlocks
  Langlands.HarmonicAnalysis SmoothModel Module
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {n : ℕ} {K : Type*} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) G} (P : FlagPair R completeLabel)
  (ψ : UnitaryAdditiveCharacter K)

/-- The same coordinates with the opposite order. -/
def lowerFlag : FlagPair R (fun i => -completeLabel i) where
  pair := P.pair.oppositePair
  regular := by
    change -P.pair.regular = _
    rw [P.regular]
    ext i j
    by_cases h : i = j <;> simp [h]

theorem lower_unipotent (g : G) : g ∈ P.pair.oppositePair.nilradicalSubgroup ↔
    (∀ i j, i < j → (R.toUnits g).val i j = 0) ∧ ∀ i, (R.toUnits g).val i i = 1 := by
  change g ∈ P.lowerFlag.pair.nilradicalSubgroup ↔ _
  rw [P.lowerFlag.mem_nilradicalSubgroup_iff]
  simp [IsUpper,IsUnitDiagonal,completeLabel_strictMono.lt_iff_lt,completeLabel_strictMono.injective.eq_iff]

private abbrev Steps (n : ℕ) := {ij : Fin n × Fin n // ij.1.val + 1 = ij.2.val}

private theorem step_mul (g h : P.pair.oppositePair.nilradicalSubgroup) (i j : Fin n)
    (hij : i.val + 1 = j.val) : (R.toUnits (↑(g * h) : G)).val j i =
      (R.toUnits g).val j i + (R.toUnits h).val j i := by
  obtain ⟨ug,dg⟩ := (P.lower_unipotent _).mp g.property
  obtain ⟨uh,dh⟩ := (P.lower_unipotent _).mp h.property
  have hne : i ≠ j := by omega
  rw [Subgroup.coe_mul,map_mul,Units.val_mul,Matrix.mul_apply,
    ← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset (Fin n))) (by
      intro k _ hk
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
      rcases lt_or_ge j k with hlt | hle
      · rw [ug j k hlt,zero_mul]
      · rw [uh k i (by omega),mul_zero])]
  simp [hne,dg,dh]

/-- Negative sum of the first subdiagonal entries, in the signed Weyl convention. -/
def lowerCoordinate (g : P.pair.oppositePair.nilradicalSubgroup) : K :=
  -∑ s : Steps n, (R.toUnits g).val s.val.2 s.val.1

theorem lowerCoordinate_one : P.lowerCoordinate 1 = 0 := by
  unfold lowerCoordinate
  rw [Finset.sum_eq_zero,neg_zero]
  intro s _
  have hs := s.property
  simp [show s.val.2 ≠ s.val.1 by omega]

theorem lowerCoordinate_mul (g h : P.pair.oppositePair.nilradicalSubgroup) :
    P.lowerCoordinate (g * h) = P.lowerCoordinate g + P.lowerCoordinate h := by
  unfold lowerCoordinate
  rw [← neg_add,← Finset.sum_add_distrib]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun s _ => P.step_mul g h _ _ s.property)

/-- Opposite unipotent character with value `ψ(-x)` on the lower simple root. -/
def lowerCharacter : P.pair.oppositePair.nilradicalSubgroup →* ℂˣ where
  toFun g := Units.mk0 (ψ.complex (P.lowerCoordinate g))
    (norm_ne_zero_iff.mp (by rw [ψ.norm_complex]; exact one_ne_zero))
  map_one' := by
    apply Units.ext
    change ψ.complex (P.lowerCoordinate 1) = 1
    rw [P.lowerCoordinate_one,AddChar.map_zero_eq_one]
  map_mul' g h := by
    apply Units.ext
    change ψ.complex (P.lowerCoordinate (g * h)) =
      ψ.complex (P.lowerCoordinate g) * ψ.complex (P.lowerCoordinate h)
    rw [P.lowerCoordinate_mul,AddChar.map_add_eq_mul]

theorem continuous_lowerCharacter : Continuous (fun g => (P.lowerCharacter ψ g : ℂ)) := by
  apply ψ.continuous_complex.comp (f := P.lowerCoordinate)
  apply Continuous.neg
  refine continuous_finsetSum _ fun s _ => ?_
  have hc : Continuous (fun g : P.pair.oppositePair.nilradicalSubgroup => (R.toUnits g).val) :=
    Units.continuous_val.comp (R.isEmbedding.continuous.comp continuous_subtype_val)
  exact (continuous_apply s.val.1).comp ((continuous_apply s.val.2).comp hc)

theorem lowerCharacter_single {i j : Fin n} (hij : i.val + 1 = j.val) (x : K)
    (g : P.pair.oppositePair.nilradicalSubgroup)
    (hg : (R.toUnits g).val = 1 + Matrix.single j i x) :
    (P.lowerCharacter ψ g : ℂ) = ψ.complex (-x) := by
  change ψ.complex (P.lowerCoordinate g) = _
  unfold lowerCoordinate
  rw [Finset.sum_eq_single (⟨(i,j),hij⟩ : Steps n)]
  · simp [hg,show j ≠ i by omega]
  · intro s _ hs
    have h := s.property
    have hn : ¬ (j = s.val.2 ∧ i = s.val.1) := fun e => hs (Subtype.ext (Prod.ext e.2.symm e.1.symm))
    simp [hg,show s.val.2 ≠ s.val.1 by omega,hn]
  · simp

private theorem simple_neg {α : Dual ℝ P.pair.splitPart}
    (h : α ∈ P.pair.oppositePair.simpleRestrictedRoots) : -α ∈ P.pair.simpleRestrictedRoots := by
  have hop : ∀ β ∈ P.pair.positiveRoots, -β ∈ P.pair.oppositePair.positiveRoots := by
    intro β hβ
    refine ⟨P.pair.isRoot_neg hβ.1,?_⟩
    change 0 < (-β) (-P.pair.regularElement)
    simpa using hβ.2
  refine ⟨⟨P.pair.isRoot_neg h.1.1,?_⟩,fun β hβ γ hγ he => h.2 _ (hop _ hβ) _ (hop _ hγ) ?_⟩
  · change 0 < -α P.pair.regularElement
    rw [← map_neg]
    exact h.1.2
  · rw [← neg_add,← he,neg_neg]

omit [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)] in
theorem exp_single {i j : Fin n} (h : i ≠ j) (x : K) :
    NormedSpace.exp (Matrix.single i j x) = 1 + Matrix.single i j x := by
  have hsq : Matrix.single i j x * Matrix.single i j x = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ h.symm _
  rw [NormedSpace.exp_eq_tsum ℝ]
  beta_reduce
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro k hk
    simp only [Finset.mem_range,not_lt] at hk
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add,sq,hsq,zero_mul,smul_zero]

/-- Identity position of the lower Whittaker character for a full linear group. -/
theorem generic_lowerCharacter (hd : R.dagger = AlgebraInvolution.ofStar)
    (hall : ∀ X, X ∈ R.lieAlgebra) :
    GenericPosition P.pair.oppositePair (P.lowerCharacter ψ) 1 := by
  refine ⟨P.complete_minimal,R.maximalCompact.one_mem,by simp,P.continuous_lowerCharacter ψ,
    fun _ => ψ.norm_complex _,?_⟩
  intro α hα
  obtain ⟨i,j,hij,he⟩ := P.simple_entryWeight hd hall (P.simple_neg hα)
  have he' : P.entryWeight j i = α := by
    rw [← neg_neg α,← he]
    ext H
    simp only [entryWeight_apply,LinearMap.neg_apply,map_sub]
    abel
  obtain ⟨x,hx⟩ : ∃ x : K, ψ.complex (-x) ≠ 1 := by
    by_contra! ht
    apply ψ.nontrivial
    ext x
    change ψ.complex x = 1
    simpa using ht (-x)
  let X : R.lieAlgebra := ⟨Matrix.single j i x,hall _⟩
  have hX : X.val ∈ P.pair.oppositePair.rootSpace α := by
    rw [← he']
    exact P.single_rootSpace hd hall j i x
  let u : P.pair.oppositePair.nilradicalSubgroup :=
    ⟨R.exp X,P.pair.oppositePair.exp_mem_nilradicalSubgroup
      (P.pair.oppositePair.rootSpace_le_nilradical hα.1 hX)⟩
  refine ⟨X,hX,u,by simp [u],fun h => hx ?_⟩
  have hu : (R.toUnits u).val = 1 + Matrix.single j i x := by
    change (R.toUnits (R.exp X)).val = _
    rw [R.coe_toUnits_exp]
    exact exp_single (show j ≠ i by omega) x
  rw [← P.lowerCharacter_single ψ hij x u hu,h,Units.val_one]

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair
