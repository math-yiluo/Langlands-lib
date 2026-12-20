import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Sequences

/-! # Lifting fixed points through a topologically unipotent subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Filter Function Topology

variable {H : Type*} [CommGroup H] [TopologicalSpace H]
  {Q : Subgroup H} {p : ℕ}

/-- The positive subgroup in a compact group is open, and membership is
detected by convergence of the successive powers with exponents `p ^ n`. -/
structure PowerKernel (p : ℕ) (Q : Subgroup H) : Prop where
  isOpen : IsOpen (Q : Set H)
  mem : ∀ x, x ∈ Q ↔ Tendsto (fun n : ℕ => x ^ (p ^ n)) atTop (𝓝 1)

namespace PowerKernel

theorem injective_pow (h : PowerKernel p Q) : Injective (fun a : H ⧸ Q => a ^ p) := by
  intro a b
  induction a using QuotientGroup.induction_on with | _ x =>
  induction b using QuotientGroup.induction_on with | _ y =>
  change ((x : H ⧸ Q) ^ p = (y : H ⧸ Q) ^ p) → _
  rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow, QuotientGroup.eq, QuotientGroup.eq,
    ← inv_pow, ← mul_pow, h.mem, h.mem]
  intro ht
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [pow_succ', pow_mul] using ht

theorem stable (h : PowerKernel p Q) {σ : H →* H} (hσ : Continuous σ) :
    Q ≤ Q.comap σ := by
  intro x hx
  apply (h.mem _).mpr
  simpa only [map_one, Function.comp_def, map_pow] using
    (hσ.tendsto 1).comp ((h.mem x).mp hx)

variable [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [FirstCountableTopology H]
  [Finite (H ⧸ Q)]

/-- Every invariant coset has an invariant representative. -/
theorem lift_fixed (h : PowerKernel p Q) {σ : H →* H} (hσ : Continuous σ)
    (x : H) (hx : x⁻¹ * σ x ∈ Q) : ∃ y : H, σ y = y ∧ x⁻¹ * y ∈ Q := by
  obtain ⟨k, hk, hper⟩ := mem_periodicPts.mp (h.injective_pow.mem_periodicPts (x : H ⧸ Q))
  let u := fun n : ℕ => x ^ (p ^ (k * n))
  have hu (n : ℕ) : x⁻¹ * u n ∈ Q := by
    apply QuotientGroup.eq.mp
    have hn := (hper.mul_const n).eq
    rw [pow_iterate] at hn
    rw [show u n = x ^ (p ^ (k * n)) from rfl, QuotientGroup.mk_pow]
    exact hn.symm
  obtain ⟨y, φ, hφ, hy⟩ := CompactSpace.tendsto_subseq u
  have hδ : Tendsto (fun n => (u (φ n))⁻¹ * σ (u (φ n))) atTop (𝓝 1) := by
    have hm : Tendsto (fun n => k * φ n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ hk) hφ.tendsto_atTop
    simpa only [u, comp_def, mul_pow, inv_pow, map_pow] using ((h.mem _).mp hx).comp hm
  refine ⟨y, (inv_mul_eq_one.mp (tendsto_nhds_unique (hy.inv.mul
    ((hσ.tendsto y).comp hy)) hδ)).symm, ?_⟩
  exact (Q.isClosed_of_isOpen h.isOpen).mem_of_tendsto (tendsto_const_nhds.mul hy)
    (Eventually.of_forall fun n => hu (φ n))

/-- For an endomorphism of prime power period, the index modulo the prime
is the index on its fixed group, presented by `i`. -/
theorem index_modEq (h : PowerKernel p Q) {G : Type*} [CommGroup G] {P : Subgroup G}
    (i : G →* H) (hi : Q.comap i = P) {σ : H →* H} (hσ : Continuous σ)
    (hfix : ∀ y, σ y = y ↔ ∃ x, i x = y) {ℓ r : ℕ} (hℓ : Nat.Prime ℓ)
    (hper : ∀ y, σ^[ℓ ^ r] y = y) : Q.index ≡ P.index [MOD ℓ] := by
  classical
  let : Fact ℓ.Prime := ⟨hℓ⟩
  let := Fintype.ofFinite (H ⧸ Q)
  let f : Function.End (H ⧸ Q) := fun a => QuotientGroup.map Q Q σ (h.stable hσ) a
  have hf : f ^ (ℓ ^ r) = 1 := by
    have hq : Semiconj (QuotientGroup.mk' Q) σ f := fun _ => rfl
    funext z
    induction z using QuotientGroup.induction_on with | _ y =>
    exact ((hq.iterate_right (ℓ ^ r)) y).symm.trans (congrArg (QuotientGroup.mk' Q) (hper y))
  let j := QuotientGroup.map P Q i hi.ge
  have hj : Injective j := by
    refine (injective_iff_map_eq_one j).mpr fun a => ?_
    induction a using QuotientGroup.induction_on with | _ x =>
    intro hx
    apply (QuotientGroup.eq_one_iff x).mpr
    rw [← hi]
    exact (QuotientGroup.eq_one_iff (i x)).mp hx
  have hj' (a) : j a ∈ f.fixedPoints := by
    induction a using QuotientGroup.induction_on with | _ x =>
    exact congrArg (QuotientGroup.mk' Q) ((hfix (i x)).mpr ⟨x, rfl⟩)
  let J : G ⧸ P → f.fixedPoints := fun a => ⟨j a, hj' a⟩
  have hJ : Bijective J := by
    refine ⟨fun _ _ h => hj (congrArg Subtype.val h), ?_⟩
    rintro ⟨z, hz⟩
    induction z using QuotientGroup.induction_on with | _ y =>
    have hy : (y : H ⧸ Q) = (σ y : H ⧸ Q) := (mem_fixedPoints_iff.mp hz).symm
    obtain ⟨z, hz', hzy⟩ := h.lift_fixed hσ y (QuotientGroup.eq.mp hy)
    obtain ⟨x, rfl⟩ := (hfix _).mp hz'
    exact ⟨x, Subtype.ext (QuotientGroup.eq.mpr hzy).symm⟩
  rw [Subgroup.index_eq_card, Subgroup.index_eq_card, Nat.card_congr (Equiv.ofBijective J hJ)]
  simpa only [← Nat.card_eq_fintype_card] using Equiv.Perm.card_fixedPoints_modEq hf

end PowerKernel
end Langlands.Endoscopy.Weighted
