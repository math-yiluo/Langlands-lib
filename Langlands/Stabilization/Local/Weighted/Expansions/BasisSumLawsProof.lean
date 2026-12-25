import Langlands.Stabilization.Local.Weighted.Expansions.BasisSumLaws

/-! # Regrouping and the rank sign for the basis sums -/

noncomputable section
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v
variable {I : Type} {S B : Finset (I → ℤ)} {n : ℕ} {J K : Submodule ℤ (I → ℤ)}

lemma mem_rootBases : B ∈ rootBases S n ↔
    ∃ α : Fin n → I → ℤ, Permitted S α ∧ Set.range α = (B : Set (I → ℤ)) := by
  classical
  rw [rootBases, Finset.mem_filter]
  refine and_iff_right_of_imp fun ⟨α, hα, he⟩ => Finset.mem_powerset.mpr ?_
  intro β hβ
  obtain ⟨i, rfl⟩ := he.symm ▸ (show β ∈ (B : Set (I → ℤ)) from hβ)
  exact hα.1 i

lemma mem_basesIn : B ∈ basesIn S n J ↔ B ∈ rootBases S n ∧ rootLattice B = J := by
  classical
  exact Finset.mem_filter

private lemma enumeration {α : Fin n → I → ℤ} (hα : Permitted S α)
    (he : Set.range α = (B : Set (I → ℤ))) [DecidableEq (I → ℤ)] :
    B = Finset.univ.image α ∧ Function.Injective α := by
  refine ⟨Finset.coe_injective (by simp [← he]), fun i j h => hα.2.injective ?_⟩
  exact funext fun k => by simp [h]

lemma card_rootBase (hB : B ∈ rootBases S n) : B.card = n := by
  classical
  obtain ⟨α, hα, he⟩ := mem_rootBases.mp hB
  obtain ⟨rfl, hi⟩ := enumeration hα he
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

lemma rootLattice_mem (hB : B ∈ rootBases S n) : rootLattice B ∈ classes S n := by
  classical
  obtain ⟨α, hα, he⟩ := mem_rootBases.mp hB
  refine Finset.mem_image.mpr ⟨fun i => ⟨α i, hα.1 i⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hα⟩, ?_⟩
  exact congrArg (Submodule.span ℤ) he

lemma nonempty_basesIn : J ∈ classes S n ↔ (basesIn S n J).Nonempty := by
  classical
  constructor
  · intro hJ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hJ
    let β := Subtype.val ∘ α
    have he : Set.range β = ((Finset.univ.image β : Finset (I → ℤ)) : Set (I → ℤ)) := by simp
    refine ⟨_, mem_basesIn.mpr ⟨mem_rootBases.mpr ⟨β, (Finset.mem_filter.mp hα).2, he⟩, ?_⟩⟩
    exact congrArg (Submodule.span ℤ) he.symm
  · rintro ⟨B, hb⟩
    obtain ⟨hB, rfl⟩ := mem_basesIn.mp hb
    exact rootLattice_mem hB

lemma basesIn_restrict (S : Finset (I → ℤ)) (n : ℕ) (h : K ≤ J) :
    basesIn (rootsIn S J) n K = basesIn S n K := by
  classical
  ext B
  simp only [mem_basesIn, mem_rootBases]
  constructor
  · rintro ⟨⟨α, ⟨hm, hi⟩, he⟩, hb⟩
    exact ⟨⟨α, ⟨fun i => (Finset.mem_filter.mp (hm i)).1, hi⟩, he⟩, hb⟩
  · rintro ⟨⟨α, ⟨hm, hi⟩, he⟩, hb⟩
    refine ⟨⟨α, ⟨fun i => Finset.mem_filter.mpr ⟨hm i, h ?_⟩, hi⟩, he⟩, hb⟩
    rw [← hb]
    exact Submodule.subset_span (he ▸ Set.mem_range_self i)

/-- Classes are the nonempty fibers of `rootLattice`, bases have `n` elements, fibers are
stable under restriction, and a base spanning every root gives the greatest class. -/
theorem basisPartition : BasisPartitionStatement := by
  classical
  intro I S n
  refine ⟨fun _ => nonempty_basesIn, fun _ => card_rootBase, fun _ _ => basesIn_restrict S n, ?_⟩
  intro B hB h
  refine ⟨rootLattice_mem hB, ?_⟩
  intro K hK
  obtain ⟨D, hd⟩ := nonempty_basesIn.mp hK
  obtain ⟨hD, rfl⟩ := mem_basesIn.mp hd
  have hsub : D ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  exact Submodule.span_le.mpr fun α ha => h α (hsub ha)

section Weight

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (χ : (I → ℤ) → Module.Dual ℝ E) (ρ : (I → ℤ) → E)

lemma basisWeight_empty : basisWeight χ ρ ∅ = 1 := by
  classical
  simp [basisWeight, rootVolume, Matrix.det_isEmpty]

lemma basisWeight_neg (B : Finset (I → ℤ)) :
    basisWeight χ (-ρ) B = (-1 : ℝ) ^ B.card * basisWeight χ ρ B := by
  classical
  have hv : rootVolume (-ρ) B = rootVolume ρ B := by
    have he : Matrix.gram ℝ (fun α : B => (-ρ) α) = Matrix.gram ℝ (fun α : B => ρ α) := by
      ext
      simp [Matrix.gram]
    unfold rootVolume
    rw [he]
  simp only [basisWeight, hv, Pi.neg_apply, map_neg, Real.sign_neg]
  simp_rw [← neg_one_mul (Real.sign _), Finset.prod_mul_distrib, Finset.prod_const]
  ring

/-- The empty weight is one, a zero vector gives weight zero, and negation gives the
sign `(-1) ^ #B`. -/
theorem basisWeight_laws : BasisWeightStatement.{v} := by
  intro I E _ _ χ ρ
  refine ⟨basisWeight_empty χ ρ, ?_, basisWeight_neg χ ρ⟩
  intro B α hα he
  unfold basisWeight
  rw [Finset.prod_eq_zero hα (by simp [he]), mul_zero]

end Weight

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype I]

lemma basisProduct_mem (hB : B ∈ basesIn S n J) :
    basisProduct F B ∈ representatives F S n J := by
  classical
  obtain ⟨hb, rfl⟩ := mem_basesIn.mp hB
  obtain ⟨α, hα, he⟩ := mem_rootBases.mp hb
  apply Submodule.subset_span
  refine ⟨α, hα, congrArg (Submodule.span ℤ) he, ?_⟩
  obtain ⟨rfl, hi⟩ := enumeration hα he
  funext a
  exact Finset.prod_image hi.injOn

lemma classSum_mem (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ))
    (b : Finset (I → ℤ) → ℝ) : classSum F S n J b ∈ representatives F S n J :=
  Submodule.sum_mem _ fun _ hb => Submodule.smul_mem _ _ (basisProduct_mem F hb)

lemma sum_classSum (S : Finset (I → ℤ)) (n : ℕ) (b : Finset (I → ℤ) → ℝ) :
    (∑ J ∈ classes S n, classSum F S n J b) = basisSum F S n b := by
  classical
  exact Finset.sum_fiberwise_of_maps_to (g := rootLattice) (s := rootBases S n)
    (t := classes S n) (fun _ hb => rootLattice_mem hb) (fun B => (b B : ℂ) • basisProduct F B)

omit [Fintype I] in
lemma basesIn_zero (S : Finset (I → ℤ)) : basesIn S 0 ⊥ = {∅} := by
  classical
  ext B
  rw [Finset.mem_singleton]
  constructor
  · exact fun h => Finset.card_eq_zero.mp (card_rootBase (mem_basesIn.mp h).1)
  · rintro rfl
    refine mem_basesIn.mpr ⟨mem_rootBases.mpr ⟨Fin.elim0, ?_, by simp⟩, by simp [rootLattice]⟩
    exact ⟨fun i => Fin.elim0 i, linearIndependent_empty_type⟩

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma inverseClassSum_eq (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ))
    (χ : (I → ℤ) → Module.Dual ℝ E) (ρ : (I → ℤ) → E) :
    inverseClassSum F S n J (basisWeight χ ρ) = classSum F S n J (basisWeight χ (-ρ)) := by
  unfold inverseClassSum classSum
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro B hb
  rw [basisWeight_neg, card_rootBase (mem_basesIn.mp hb).1, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, smul_smul]

/-- Regrouping by classes, membership in `U`, restriction, rank zero and the rank sign. -/
theorem basisRegrouping : BasisRegroupingStatement.{u,v} := by
  intro K _ _ _ _ I _ S n
  constructor
  · intro b
    refine ⟨sum_classSum K S n b, ?_, ?_⟩
    · intro J
      have h := classSum_mem K S n J b
      exact ⟨⟨_, h, rfl⟩, ⟨_, (representatives K S n J).smul_mem ((-1 : ℂ)^n) h, rfl⟩⟩
    · intro J L h
      rw [classSum, basesIn_restrict S n h]
      rfl
  · intro E _ _ χ ρ
    refine ⟨?_, fun J => inverseClassSum_eq K S n J χ ρ, ?_⟩
    · ext a
      simp [classSum, basesIn_zero, basisWeight_empty, basisProduct]
    · simp_rw [← inverseClassSum_eq, inverseClassSum, ← Finset.smul_sum, sum_classSum]

/-- The finite sum calculations of MW II.3.1–2. -/
theorem basisSumLaws : BasisSumLawsStatement.{u,v} :=
  ⟨basisPartition, basisWeight_laws, basisRegrouping⟩

end Langlands.Stabilization.Local.Weighted.Expansions
