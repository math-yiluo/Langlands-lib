import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Langlands.Global.Factors.DivisorEulerProduct

/-! # Rearrangements of sums over quotients and fibres -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

section Quotient

variable {G : Type*} [CommGroup G] {P Q : Subgroup G}

/-- For subgroups `P ≤ Q` of a commutative group, the quotient by `P` is in bijection with the
product of the quotient by `Q` and the quotient `Q / P`. -/
theorem bijective_quotientProd (hPQ : P ≤ Q) :
    Function.Bijective fun p : (G ⧸ Q) × (Q ⧸ P.subgroupOf Q) =>
      (QuotientGroup.mk (p.1.out * ((p.2.out : Q) : G)) : G ⧸ P) := by
  constructor
  · rintro ⟨y, z⟩ ⟨y', z'⟩ h
    simp only at h
    have hP := QuotientGroup.eq.mp h
    have hQ : (y.out * ((z.out : Q) : G))⁻¹ * (y'.out * ((z'.out : Q) : G)) ∈ Q := hPQ hP
    have hy : y = y' := by
      rw [← QuotientGroup.out_eq' y, ← QuotientGroup.out_eq' y']
      apply QuotientGroup.eq.mpr
      have h1 : y.out⁻¹ * y'.out = ((z.out : Q) : G) *
          ((y.out * ((z.out : Q) : G))⁻¹ * (y'.out * ((z'.out : Q) : G))) *
            ((z'.out : Q) : G)⁻¹ := by group
      rw [h1]
      exact Q.mul_mem (Q.mul_mem (z.out : Q).property hQ) (Q.inv_mem (z'.out : Q).property)
    subst hy
    have hz : z = z' := by
      rw [← QuotientGroup.out_eq' z, ← QuotientGroup.out_eq' z']
      apply QuotientGroup.eq.mpr
      rw [Subgroup.mem_subgroupOf]
      have h1 : ((z.out⁻¹ * z'.out : Q) : G) =
          (y.out * ((z.out : Q) : G))⁻¹ * (y.out * ((z'.out : Q) : G)) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
      rw [h1]
      exact hP
    rw [hz]
  · intro x
    obtain ⟨g, hg⟩ : ∃ g : G, g = x.out := ⟨_, rfl⟩
    have hgx : (QuotientGroup.mk g : G ⧸ P) = x := by rw [hg]; exact QuotientGroup.out_eq' x
    obtain ⟨y, hy⟩ : ∃ y : G ⧸ Q, y = QuotientGroup.mk g := ⟨_, rfl⟩
    have hq : y.out⁻¹ * g ∈ Q := by
      rw [hy]
      exact QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
    obtain ⟨z, hzdef⟩ : ∃ z : Q ⧸ P.subgroupOf Q, z = QuotientGroup.mk ⟨y.out⁻¹ * g, hq⟩ :=
      ⟨_, rfl⟩
    refine ⟨(y, z), ?_⟩
    simp only
    rw [← hgx]
    apply QuotientGroup.eq.mpr
    have hz' : (z.out)⁻¹ * ⟨y.out⁻¹ * g, hq⟩ ∈ P.subgroupOf Q := by
      rw [hzdef]
      exact QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
    rw [Subgroup.mem_subgroupOf] at hz'
    have h1 : (y.out * ((z.out : Q) : G))⁻¹ * g = (((z.out)⁻¹ * ⟨y.out⁻¹ * g, hq⟩ : Q) : G) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
    rw [h1]
    exact hz'

/-- A sum over the quotient by `P` of a function invariant under `Q ⊇ P` is the relative index
times the sum over the quotient by `Q`. -/
theorem tsum_quotient_eq_relIndex_mul (hPQ : P ≤ Q) [Finite (Q ⧸ P.subgroupOf Q)]
    (Θ : G → ℂ) (hΘ : ∀ g, ∀ q ∈ Q, Θ (g * q) = Θ g)
    (hs : Summable fun y : G ⧸ Q => ‖Θ y.out‖) :
    ∑' x : G ⧸ P, Θ x.out = (P.relIndex Q : ℂ) * ∑' y : G ⧸ Q, Θ y.out := by
  classical
  let e := Equiv.ofBijective _ (bijective_quotientProd (G := G) hPQ)
  have hval (p : (G ⧸ Q) × (Q ⧸ P.subgroupOf Q)) : Θ (e p).out = Θ p.1.out := by
    obtain ⟨r, hr, hre⟩ : ∃ r ∈ P, (e p).out = p.1.out * ((p.2.out : Q) : G) * r := by
      refine ⟨(p.1.out * ((p.2.out : Q) : G))⁻¹ * (e p).out, ?_, by group⟩
      have := P.inv_mem (QuotientGroup.eq.mp (QuotientGroup.out_eq' (e p)))
      simpa using this
    rw [hre, hΘ _ r (hPQ hr), hΘ _ _ (p.2.out : Q).property]
  rw [← e.tsum_eq]
  simp only [hval]
  have : Fintype (Q ⧸ P.subgroupOf Q) := Fintype.ofFinite _
  rw [Summable.tsum_prod]
  · simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [tsum_mul_left]
    congr 1
    rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
  · have h1 : Summable fun _ : Q ⧸ P.subgroupOf Q => ‖(1 : ℂ)‖ :=
      (hasSum_fintype _).summable
    simpa using summable_mul_of_summable_norm (f := fun y : G ⧸ Q => Θ y.out)
      (g := fun _ : Q ⧸ P.subgroupOf Q => (1 : ℂ)) hs h1

/-- The family over the quotient by `P` is absolutely summable when the family over the
quotient by `Q` is. -/
theorem summable_norm_quotient (hPQ : P ≤ Q) [Finite (Q ⧸ P.subgroupOf Q)]
    (Θ : G → ℂ) (hΘ : ∀ g, ∀ q ∈ Q, Θ (g * q) = Θ g)
    (hs : Summable fun y : G ⧸ Q => ‖Θ y.out‖) :
    Summable fun x : G ⧸ P => ‖Θ x.out‖ := by
  classical
  let e := Equiv.ofBijective _ (bijective_quotientProd (G := G) hPQ)
  have hval (p : (G ⧸ Q) × (Q ⧸ P.subgroupOf Q)) : Θ (e p).out = Θ p.1.out := by
    obtain ⟨r, hr, hre⟩ : ∃ r ∈ P, (e p).out = p.1.out * ((p.2.out : Q) : G) * r := by
      refine ⟨(p.1.out * ((p.2.out : Q) : G))⁻¹ * (e p).out, ?_, by group⟩
      have := P.inv_mem (QuotientGroup.eq.mp (QuotientGroup.out_eq' (e p)))
      simpa using this
    rw [hre, hΘ _ r (hPQ hr), hΘ _ _ (p.2.out : Q).property]
  rw [← e.summable_iff]
  simp only [Function.comp_def, hval]
  have : Fintype (Q ⧸ P.subgroupOf Q) := Fintype.ofFinite _
  have h1 : Summable fun _ : Q ⧸ P.subgroupOf Q => ‖(1 : ℝ)‖ := (hasSum_fintype _).summable
  have hs' : Summable fun y : G ⧸ Q => ‖‖Θ y.out‖‖ := by simpa using hs
  simpa using summable_mul_of_summable_norm (f := fun y : G ⧸ Q => ‖Θ y.out‖)
    (g := fun _ : Q ⧸ P.subgroupOf Q => (1 : ℝ)) hs' h1

end Quotient

section Euler

open Langlands.Global.DivisorEulerProduct

universe u

/-- An Euler product whose divisor coefficients are the values of a family indexed injectively
by divisors, and vanish off its range, has product the sum of that family. -/
theorem hasProd_of_divisor {ι : Type u} {C : Type*} (S₀ : Finset ι) (h : ι → ℤ → ℂ)
    (hzero : ∀ i ∉ S₀, h i 0 = 1)
    (hh : Summable (fun p : ι × ℤ => if p.2 = 0 then (0 : ℝ) else ‖h p.1 p.2‖))
    (term : C → ℂ) (div : C → ι →₀ ℤ) (hdiv : Function.Injective div)
    (hterm : ∀ c, term c = coefficient S₀ h (div c))
    (hsupp : ∀ d, coefficient S₀ h d ≠ 0 → d ∈ Set.range div) :
    HasProd (fun i => ∑' k, h i k) (∑' c, term c) := by
  have hp := hasProd_tsum S₀ h hzero hh
  have heq : ∑' c, term c = ∑' d, coefficient S₀ h d := by
    simp only [hterm]
    exact hdiv.tsum_eq fun d hd => hsupp d hd
  rw [heq]
  exact hp

/-- Fibrewise summation of an absolutely summable family. -/
theorem tsum_fiberwise_of_summable_norm {C β : Type*} {term : C → ℂ}
    (hs : Summable fun c => ‖term c‖) (π : C → β) :
    ∑' b, ∑' c : π ⁻¹' {b}, term c = ∑' c, term c :=
  (hs.of_norm.hasSum.tsum_fiberwise π).tsum_eq

end Euler

section Assembly

variable {G : Type*} [CommGroup G] {P Q : Subgroup G} {C : Type*}

/-- **Assembly of a sum over a quotient from fibrewise Dirichlet sums.** Let `Θ` be invariant
under `Q ⊇ P`, vanish off the image of `π : C → G / Q`, and over each point of that image be the
sum of an absolutely summable family `term` over the fibre of `π`. Then the sum of `Θ` over
`G / P` is the relative index of `P` in `Q` times the sum of `term`. -/
theorem tsum_quotient_eq_relIndex_mul_tsum (hPQ : P ≤ Q) [Finite (Q ⧸ P.subgroupOf Q)]
    (Θ : G → ℂ) (hΘ : ∀ g, ∀ q ∈ Q, Θ (g * q) = Θ g) (term : C → ℂ)
    (hterm : Summable fun c => ‖term c‖) (π : C → G ⧸ Q)
    (hzero : ∀ y : G ⧸ Q, y ∉ Set.range π → Θ y.out = 0)
    (hfib : ∀ c : C, HasSum (fun c' : π ⁻¹' {π c} => term c') (Θ (π c).out)) :
    ∑' x : G ⧸ P, Θ x.out = (P.relIndex Q : ℂ) * ∑' c, term c := by
  have hval : ∀ y : G ⧸ Q, HasSum (fun c' : π ⁻¹' {y} => term c') (Θ y.out) := by
    intro y
    by_cases hy : y ∈ Set.range π
    · obtain ⟨c, rfl⟩ := hy
      exact hfib c
    · rw [hzero y hy]
      have he : IsEmpty (π ⁻¹' {y}) := ⟨fun c => hy ⟨c.1, c.2⟩⟩
      exact hasSum_empty
  have hnorm : ∀ y : G ⧸ Q, ‖Θ y.out‖ ≤ ∑' c' : π ⁻¹' {y}, ‖term c'‖ := by
    intro y
    rw [← (hval y).tsum_eq]
    exact norm_tsum_le_tsum_norm (hterm.comp_injective Subtype.val_injective)
  have hsumN : Summable fun y : G ⧸ Q => ∑' c' : π ⁻¹' {y}, ‖term c'‖ :=
    (hterm.hasSum.tsum_fiberwise π).summable
  have hs : Summable fun y : G ⧸ Q => ‖Θ y.out‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm hsumN
  rw [tsum_quotient_eq_relIndex_mul hPQ Θ hΘ hs]
  congr 1
  rw [← tsum_fiberwise_of_summable_norm hterm π]
  exact tsum_congr fun y => (hval y).tsum_eq.symm

end Assembly

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
