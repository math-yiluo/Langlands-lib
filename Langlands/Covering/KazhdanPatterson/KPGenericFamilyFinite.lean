import Langlands.Covering.KazhdanPatterson.KPGenericPrincipalBound

/-! # Finiteness of generic families from principal projection traces -/

noncomputable section

namespace Langlands.KazhdanPatterson

open ValuativeRel Conductor Filter _root_.Topology PrincipalLayer
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

/-- Families with individual eventual lower bounds and a common
upper bound on the sum along a cofinal set have finite index type. -/
theorem finite_of_principal_growth {ι : Type} (d : ι → ℕ → ℕ) (Q B : ℕ → ℕ) (A : ℕ)
    (hQ : ∀ m, 0 < Q m) (hB : ∀ᶠ m in atTop, B m = A * Q m)
    (hl : ∀ i, ∀ᶠ m in atTop, Q m ≤ d i m) (C : ℝ)
    (hu : ∃ᶠ m in atTop, (Summable fun i => (d i m : ℂ)) ∧
      ‖∑' i, (d i m : ℂ)‖ ≤ C * B m) : Finite ι := by
  by_contra! h
  obtain ⟨k,hk⟩ := exists_nat_gt (C * A)
  obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq ι k
  have hall : ∀ᶠ m in atTop, ∀ i ∈ s, Q m ≤ d i m := (eventually_all_finset s).mpr (fun i _ => hl i)
  obtain ⟨m,⟨hsum,hup⟩,he,hlo⟩ := (hu.and_eventually (hB.and hall)).exists
  have hpos : 0 < (Q m : ℝ) := by exact_mod_cast hQ m
  apply hk.not_ge
  apply le_of_mul_le_mul_right _ hpos
  rw [mul_assoc, ← Nat.cast_mul A (Q m), ← he, ← hs]
  have hreal := Complex.hasSum_re hsum.hasSum
  calc
    (s.card : ℝ) * Q m = ∑ _i ∈ s, (Q m : ℝ) := by simp
    _ ≤ ∑ i ∈ s, (d i m : ℂ).re := Finset.sum_le_sum fun i hi => by
      rw [Complex.natCast_re]; exact_mod_cast hlo i hi
    _ ≤ (∑' i, (d i m : ℂ)).re := by
      rw [Complex.re_tsum hsum]
      exact hreal.summable.sum_le_tsum s (fun i _ => by simp)
    _ ≤ _ := (Complex.re_le_norm _).trans hup

/-- A family of admissible generic local tuples is finite if its summed products
of principal dimensions have the expected upper bound along a cofinal set. -/
def KPGenericFamilyFiniteStatement : Prop :=
  ∀ (T : Type) [Fintype T] (F : T → Type) [∀ v, Field (F v)] [∀ v, ValuativeRel (F v)]
    [∀ v, TopologicalSpace (F v)] [∀ v, IsNonarchimedeanLocalField (F v)] (r n : ℕ)
    (σ : ∀ v, CentralTwoCocycle (GeneralLinear (r+1) (F v)) (rootsOfUnity n (F v)))
    (D : ∀ v, LocalSplitData (projection (σ v))) (hn : ∀ v, (n : F v) ≠ 0),
    letI : ∀ v, TopologicalSpace (σ v).Extension := fun v => (D v).topology
    ∀ (S : ∀ v, OpenSubgroup (σ v).Extension), (∀ v, IsCompact (S v : Set (σ v).Extension) ∧
      Set.InjOn (projection (σ v)) (S v : Set (σ v).Extension)) →
    ∀ (ι : Type) (W : ι → T → Type) [∀ i v, AddCommGroup (W i v)] [∀ i v, Module ℂ (W i v)]
      (ρ : ∀ i v, Representation ℂ (σ v).Extension (W i v)),
    (∀ i v, IsAdmissible (ρ i v) ∧ ∃ ψ : UnitaryAdditiveCharacter (F v),
      Nontrivial (kpWhittakerFunctionals (σ v) (D v) (hn v) ψ (ρ i v))) →
    let d := fun i m => ∏ v, Module.finrank ℂ
      (fixedVectors (ρ i v) (upstairs (projection (σ v)) (S v) (m * 2)))
    ∀ C : ℝ, (∃ᶠ m in atTop, (Summable fun i => (d i m : ℂ)) ∧
      ‖∑' i, (d i m : ℂ)‖ ≤ C * (↑(∏ v, (Nat.card 𝓀[F v]) ^ (m*((r+1)*r))) : ℝ)) →
    Finite ι

set_option maxHeartbeats 800000 in
theorem kpGenericFamilyFinite : KPGenericFamilyFiniteStatement := by
  intro T _ F _ _ _ _ r n σ D hn S hS ι W _ _ ρ hρ d C hu
  let : ∀ v, TopologicalSpace (σ v).Extension := fun v => (D v).topology
  have h (v : T) : ∃ j : ℕ, 0 < j ∧ (principalLevelSubgroup (F v) r j : Set _) ⊆
      projection (σ v) '' (S v : Set (σ v).Extension) := by
    apply principalLevelCofinal (F v) r
    exact ((D v).isOpenMap_projection _ (S v).isOpen).mem_nhds ⟨1,(S v).one_mem,map_one _⟩
  choose j hj hj' using h
  let q := fun v => Nat.card 𝓀[F v]
  let e := (r+1)*r
  refine finite_of_principal_growth d (fun m => ∏ v, q v ^ ((m-j v)*e))
    (fun m => ∏ v, q v ^ (m*e)) (∏ v, q v ^ (j v*e)) ?_ ?_ ?_ C hu
  · exact fun _ => Finset.prod_pos fun v _ => pow_pos Nat.card_pos _
  · have hjm : ∀ᶠ m in atTop, ∀ v, j v ≤ m := eventually_all.mpr fun v => eventually_ge_atTop _
    filter_upwards [hjm] with m hm
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => by rw [← pow_add, ← add_mul, Nat.add_sub_of_le (hm v)]
  · intro i
    have hl (v : T) : ∀ᶠ m in atTop, q v ^ ((m-j v)*e) ≤
        Module.finrank ℂ
        (fixedVectors (ρ i v) (upstairs (projection (σ v)) (S v) (m * 2))) := by
      obtain ⟨ha,ψ,hψ⟩ := hρ i v
      exact kpGenericPrincipalBound (F v) r n (σ v) (D v) (hn v) (S v) (hS v).1 (hS v).2
        (j v) (hj v) (hj' v) (W i v) (ρ i v) ha ψ hψ
    filter_upwards [eventually_all.mpr hl] with m hm
    exact Finset.prod_le_prod (fun v _ => hm v)

end Langlands.KazhdanPatterson
