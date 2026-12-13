import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Length bound from a uniform power annihilating the augmentation ideal -/

noncomputable section

namespace Langlands.AbelianScheme.FrobeniusLieRank

open Module

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B] [Module.Finite K B]

private theorem generators (I : Ideal B) (hI : I ≤ nilradical B) :
    ∃ x : Fin (finrank K I.Cotangent) → I, I = Ideal.span (Set.range fun i => (x i : B)) := by
  have : IsNoetherianRing B := isNoetherian_of_tower K (inferInstance : IsNoetherian K B)
  have : Module.Finite K I.Cotangent := Module.Finite.of_surjective
    (I.toCotangent.restrictScalars K) I.toCotangent_surjective
  let e := Module.finBasis K I.Cotangent
  choose x hx using fun i => I.toCotangent_surjective (e i)
  let J := Ideal.span (Set.range fun i => (x i : B))
  refine ⟨x, le_antisymm ?_ (Ideal.span_le.mpr ?_)⟩
  · apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian I)
      (hI.trans Ideal.radical_le_jacobson)
    intro b hb
    let z : I := ⟨b,hb⟩
    let c := e.repr (I.toCotangent z)
    let a : I := ∑ i, c i • x i
    have he : I.toCotangent z = I.toCotangent a := by
      simp only [a, map_sum, LinearMap.map_smul_of_tower, hx, c, Module.Basis.sum_repr]
    have ha : (a : B) ∈ J := by
      simp only [a, Submodule.coe_sum, Submodule.coe_smul_of_tower]
      exact Submodule.sum_mem _ fun i _ => J.smul_of_tower_mem _ (Ideal.subset_span ⟨i,rfl⟩)
    change (z : B) ∈ J ⊔ I • I
    rw [← sub_add_cancel (z : B) (a : B)]
    refine Submodule.add_mem _ (Ideal.mem_sup_right ?_) (Ideal.mem_sup_left ha)
    rw [Ideal.smul_eq_mul, ← pow_two]
    exact I.toCotangent_eq.mp he
  · rintro _ ⟨i,rfl⟩
    exact (x i).2

/-- The order bound for an augmented algebra killed on its augmentation ideal
by the `q`-th power operation. -/
theorem augmentation_bound (r : B →ₐ[K] K) {q : ℕ} (hq : 0 < q)
    (h : ∀ b ∈ RingHom.ker r.toRingHom, b ^ q = 0) :
    finrank K B ≤ q ^ finrank K (RingHom.ker r.toRingHom).Cotangent := by
  classical
  let I := RingHom.ker r.toRingHom
  have hI : I ≤ nilradical B := fun b hb => mem_nilradical.mpr ⟨q, h b hb⟩
  have : IsNoetherianRing B := isNoetherian_of_tower K (inferInstance : IsNoetherian K B)
  obtain ⟨n, hn⟩ := Ideal.FG.isNilpotent_iff_le_nilradical I.fg_of_isNoetherianRing |>.mpr hI
  obtain ⟨x, hx⟩ := generators (K := K) I hI
  let d := finrank K I.Cotangent
  let m (a : Fin d → Fin q) := ∏ i, (x i : B) ^ (a i).val
  let P := Submodule.span K (Set.range m)
  have one : (1 : B) ∈ P := Submodule.subset_span ⟨fun _ => ⟨0,hq⟩, by simp [m]⟩
  have mul (i : Fin d) (b : B) (hb : b ∈ P) : (x i : B) * b ∈ P := by
    induction hb using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact P.add_mem ha hb
    | smul a b _ hb => rw [mul_smul_comm]; exact P.smul_mem a hb
    | mem b hb =>
      obtain ⟨a,rfl⟩ := hb
      unfold m
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, ← pow_succ']
      by_cases hi : (a i).val + 1 < q
      · refine Submodule.subset_span ⟨Function.update a i ⟨_,hi⟩, ?_⟩
        unfold m
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      · rw [show (a i).val + 1 = q by omega, h _ (x i).2, zero_mul]
        exact P.zero_mem
  have appr (l : ℕ) (b : B) : b ∈ P ⊔ (I ^ l).restrictScalars K := by
    induction l generalizing b with
    | zero => simp
    | succ l ih =>
      let S := P ⊔ (I ^ (l+1)).restrictScalars K
      have hb : b - algebraMap K B (r b) ∈ I := by
        change r (_ - _) = 0
        simp
      have step (z : B) (hz : z ∈ I) : ∀ c : B, c * z ∈ S := by
        rw [hx] at hz
        induction hz using Submodule.span_induction with
        | zero => simp
        | add u v _ _ hu hv => intro c; rw [mul_add]; exact S.add_mem (hu c) (hv c)
        | smul a u _ hu => intro c; rw [smul_eq_mul, ← mul_assoc]; exact hu _
        | mem z hz =>
          obtain ⟨i,rfl⟩ := hz
          intro c
          obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (ih c)
          rw [mul_comm, mul_add]
          refine S.add_mem (Submodule.mem_sup_left (mul i _ hu)) (Submodule.mem_sup_right ?_)
          change _ ∈ I ^ (l+1)
          rw [pow_succ']
          exact Ideal.mul_mem_mul (x i).2 hv
      have hs := step _ hb 1
      rw [one_mul] at hs
      refine (sub_add_cancel b (algebraMap K B (r b))) ▸ ?_
      exact S.add_mem hs (Submodule.mem_sup_left (by simpa [Algebra.smul_def] using P.smul_mem (r b) one))
  have ht : P = ⊤ := top_unique fun b _ => by simpa [hn] using appr n b
  have hc : finrank K P ≤ Fintype.card (Fin d → Fin q) := finrank_range_le_card m
  rw [ht, finrank_top] at hc
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin, Nat.card_fin] at hc
  exact hc

end Langlands.AbelianScheme.FrobeniusLieRank
