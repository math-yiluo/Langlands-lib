import Langlands.Algebra.RootValuation.CartanJets
import Langlands.Algebra.RootValuation.CartanCoefficientsProof
import Langlands.Algebra.RootValuation.TwistedBasisProof
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Rank of the linear conditions on twisted Cartan jets -/

namespace Langlands.RootValuation

open Module AffineJet

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
  {w : V ≃ₗ[k] V} {ζ : k} {ℓ n N : ℕ}

namespace TwistedBasis

variable (E : TwistedBasis w ζ ℓ n)

/-- Each row of the coefficient matrix computes the indicated coefficient on arcs. -/
theorem jetForm_truncate (N : ℕ) (x : Fin n → PowerSeries k) (a : V →ₗ[k] k)
    (j : ℕ) (hj : j < ℓ * N) :
    E.jetForm N a j (truncate N x) = a (E.expand x j) := by
  have hdiv : j / ℓ < N := (Nat.div_lt_iff_lt_mul E.period_pos).mpr (by rwa [Nat.mul_comm])
  rw [jetForm, dite_eq_left hdiv, LinearMap.sum_apply, expand, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [truncate, mul_comm]

private theorem truncate_lift (z : Fin n × Fin N → k) : truncate N (lift z) = z := by
  funext ⟨i, q⟩
  simp [truncate, lift]

/-- Testing the expanded lift of a jet against any linear form gives a linear row. -/
theorem jetForm_apply (z : Fin n × Fin N → k) (a : V →ₗ[k] k) (j : ℕ) (hj : j < ℓ * N) :
    E.jetForm N a j z = a (E.expand (lift z) j) := by
  rw [← E.jetForm_truncate N _ _ _ hj, truncate_lift]

variable [FiniteDimensional k V]

/-- A space of jets defined by independent subspace conditions on the expanded
coefficients has dimension equal to the sum of their dimensions. -/
theorem finrank_of_coefficients (N : ℕ)
    (P : Submodule k (Fin n × Fin N → k)) (S : ℕ → Submodule k V)
    (hS : ∀ j, S j ≤ weightSpace w ζ j)
    (hP : ∀ z, z ∈ P ↔ ∀ j < ℓ * N, E.expand (lift z) j ∈ S j) :
    finrank k P = ∑ j ∈ Finset.range (ℓ * N), finrank k (S j) := by
  let F : P →ₗ[k] ((j : Fin (ℓ * N)) → S j.val) :=
    { toFun := fun z j => ⟨E.expand (lift z.val) j.val, (hP _).mp z.property j.val j.isLt⟩
      map_add' := by
        intro z t
        funext j
        apply Subtype.ext
        change E.expand (lift (z.val + t.val)) j.val =
          E.expand (lift z.val) j.val + E.expand (lift t.val) j.val
        apply E.basis.ext_elem
        intro i
        simp only [← Basis.coord_apply, map_add, Finsupp.add_apply, ← E.jetForm_apply _ _ _ j.isLt]
      map_smul' := by
        intro c z
        funext j
        apply Subtype.ext
        change E.expand (lift (c • z.val)) j.val = c • E.expand (lift z.val) j.val
        apply E.basis.ext_elem
        intro i
        simp only [← Basis.coord_apply, map_smul, Finsupp.smul_apply,
          ← E.jetForm_apply _ _ _ j.isLt] }
  have hinj : Function.Injective F := by
    intro z t h
    have hz : truncate N (lift z.val) = truncate N (lift t.val) := by
      apply (E.truncate_eq_iff N _ _).mpr
      intro j hj
      exact congrArg Subtype.val (congrFun h ⟨j, hj⟩)
    apply Subtype.ext
    rwa [truncate_lift, truncate_lift] at hz
  have hsurj : Function.Surjective F := by
    intro y
    let u : ℕ → V := fun j => if h : j < ℓ * N then (y ⟨j, h⟩).val else 0
    have hu : u ∈ twistedArcs w ζ := by
      intro j
      unfold u
      split
      next hj => exact hS j (y ⟨j, hj⟩).property
      next => exact Submodule.zero_mem _
    rw [← E.range_expand] at hu
    obtain ⟨x, hx⟩ := hu
    have heq (j : ℕ) (hj : j < ℓ * N) :
        E.expand (lift (truncate N x)) j = (y ⟨j, hj⟩).val := by
      rw [(E.truncate_eq_iff N _ x).mp (truncate_lift _) j hj, hx]
      exact dite_eq_left hj
    have hxP : truncate N x ∈ P := by
      refine (hP _).mpr fun j hj => ?_
      rw [heq j hj]
      exact (y ⟨j, hj⟩).property
    exact ⟨⟨_, hxP⟩, funext fun j => Subtype.ext (heq j.val j.isLt)⟩
  rw [(LinearEquiv.ofBijective F ⟨hinj, hsurj⟩).finrank_eq, finrank_pi_fintype]
  exact Fin.sum_univ_eq_sum_range (fun j => finrank k (S j)) _

/-- The common kernel imposes exactly the coefficient subspaces `lowerSpace`. -/
theorem finrank_equations (N : ℕ)
    (α : I → V →ₗ[k] k) (m : I → ℕ) (hm : ∀ i, m i < ℓ * N) :
    finrank k (⨅ ij, LinearMap.ker (E.equations N α m ij) :
      Submodule k (Fin n × Fin N → k)) + linearCost α w ζ m (ℓ * N) = n * N := by
  have htotal := E.finrank_of_coefficients N ⊤ (weightSpace w ζ)
    (fun _ => le_rfl) (fun z =>
      ⟨fun _ j _ => E.expand_mem_weightSpace (lift z) j, fun _ => Submodule.mem_top⟩)
  rw [finrank_top, finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at htotal
  have hle (j : ℕ) : lowerSpace α w ζ m j ≤ weightSpace w ζ j := inf_le_left
  rw [E.finrank_of_coefficients N _ _ hle, htotal, linearCost,
    ← Finset.sum_add_distrib]
  · apply Finset.sum_congr rfl
    intro j _
    exact Nat.add_sub_of_le (Submodule.finrank_mono (hle j))
  · intro z
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, equations, mem_lowerSpace_iff]
    constructor
    · intro hz j hj
      refine ⟨E.expand_mem_weightSpace (lift z) j, fun i hji => ?_⟩
      rw [← E.jetForm_apply z _ j hj]
      exact hz ⟨i, j, hji⟩
    · rintro hz ⟨i, j⟩
      have hj := j.isLt.trans (hm i)
      rw [E.jetForm_apply z _ _ hj]
      exact (hz j.val hj).2 i j.isLt

end TwistedBasis

/-- The coefficient formula and the rank calculation for twisted Cartan jets. -/
theorem cartanRank : CartanRankStatement := by
  intro k V I _ _ _ _ w ζ ℓ n E N
  exact ⟨E.jetForm_truncate N, E.finrank_equations N⟩

end Langlands.RootValuation
