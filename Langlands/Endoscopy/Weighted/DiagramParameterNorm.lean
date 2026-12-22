import Langlands.Endoscopy.Weighted.DiagramLieGalois
import Langlands.Topology.ComplexCharacterExtension
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # A norm criterion for the two corrections to the transfer parameter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection Langlands.LinearAlgebra.RootDatumEllipticDescent
open Function

namespace DiagramParameter

section Cycles
variable {ι V : Type*} [AddCommGroup V] (p : Equiv.Perm ι) (a : ι → V)

private def path (i : ι) (n : ℕ) := ∑ k ∈ Finset.range n, a (p^[k] i)

private theorem add_path (i : ι) (m n : ℕ) :
    path p a i (m + n) = path p a i m + path p a (p^[m] i) n := by
  unfold path
  rw [Finset.sum_range_add]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => by rw [add_comm m k, iterate_add_apply])

private theorem loop_zero (i : ι) (h : path p a i (minimalPeriod p i) = 0)
    {n : ℕ} (hn : IsPeriodicPt p n i) : path p a i n = 0 := by
  obtain ⟨k, rfl⟩ := hn.minimalPeriod_dvd
  clear hn
  induction k with
  | zero => simp [path]
  | succ k ih =>
    rw [Nat.mul_succ, add_comm, add_path, (isPeriodicPt_minimalPeriod p i).eq, h, ih, zero_add]

private theorem path_eq_of_le (i : ι) (h : path p a i (minimalPeriod p i) = 0)
    {m n : ℕ} (hle : m ≤ n) (he : p^[m] i = p^[n] i) : path p a i m = path p a i n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [iterate_add_apply] at he
  have hk : p^[k] i = i := p.injective.iterate m he.symm
  rw [add_comm m k, add_path, loop_zero p a i h hk, hk, zero_add]

/-- Sum from each index to a common representative of its cycle.
    On cycles of sum zero this gives a primitive for the difference operator. -/
private theorem primitive [Finite ι] :
    ∃ b : ι → V, ∀ i, path p a i (minimalPeriod p i) = 0 → a i = b i - b (p i) := by
  let Q := Equiv.Perm.SameCycle.setoid p
  let q := Quotient.mk Q
  have reach (i : ι) : ∃ n : ℕ, p^[n] i = (q i).out := by
    have h : p.SameCycle i (q i).out := Quotient.exact (Quotient.out_eq (q i)).symm
    exact h.exists_nat_pow_eq
  choose n hn using reach
  refine ⟨fun i => path p a i (n i), fun i h => ?_⟩
  have he : p^[n i] i = p^[n (p i) + 1] i := by
    have hq : q i = q (p i) := Quotient.sound
      (show p.SameCycle i (p i) from Equiv.Perm.sameCycle_apply_right.mpr .rfl)
    rw [hn, iterate_succ_apply, hn, hq]
  have hh : path p a i (n i) = path p a i (n (p i) + 1) := by
    rcases le_total (n i) (n (p i) + 1) with hl | hl
    · exact path_eq_of_le p a i h hl he
    · exact (path_eq_of_le p a i h hl he.symm).symm
  change a i = path p a i (n i) - path p a (p i) (n (p i))
  rw [hh, add_comm (n (p i)), add_path]
  simp [path]

end Cycles

variable {D : BasedDatum.{0,0,0}} (θ : D.datum.Aut)

/-- Sum of a coroot over one orbit, without repeating shorter orbits. -/
def orbitSum (i : D.I) : D.Y :=
  diagramNorm (D := D) θ (minimalPeriod θ.indexEquiv i) (D.datum.coroot i)

private theorem iterate_coroot (i : D.I) (n : ℕ) :
    (diagramTwist (D := D) θ ^ n) (D.datum.coroot i) = D.datum.coroot (θ.indexEquiv^[n] i) := by
  rw [LinearEquiv.pow_apply]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, coroot_indexEquiv]
    rfl

theorem orbitSum_mem (i : D.I) : orbitSum (D := D) θ i ∈ corootLattice D := by
  simpa only [one_smul, orbitSum] using DiagramAmbient.norm_coroot_mem (D := D) θ
    (minimalPeriod θ.indexEquiv i) 1 i

theorem orbitSum_fixed (i : D.I) :
    diagramTwist (D := D) θ (orbitSum (D := D) θ i) = orbitSum (D := D) θ i := by
  let f := fun n : ℕ => D.datum.coroot (θ.indexEquiv^[n] i)
  have he : ∀ n, diagramTwist (D := D) θ (f n) = f (n + 1) := by
    intro n
    unfold f
    rw [iterate_succ_apply', coroot_indexEquiv]
    rfl
  have ho : orbitSum (D := D) θ i = ∑ n ∈ Finset.range (minimalPeriod θ.indexEquiv i), f n := by
    unfold orbitSum diagramNorm
    exact Finset.sum_congr rfl (fun n _ => iterate_coroot θ i n)
  have h := Finset.sum_range_succ' f (minimalPeriod θ.indexEquiv i)
  rw [Finset.sum_range_succ, show f (minimalPeriod θ.indexEquiv i) = f 0 from
    congrArg D.datum.coroot (isPeriodicPt_minimalPeriod θ.indexEquiv i).eq] at h
  rw [ho, map_sum]
  simp only [he]
  exact (add_right_cancel h).symm

private theorem extend_simple (b : D.I → Additive ℂˣ) :
    ∃ t : D.Y →+ Additive ℂˣ, ∀ i ∈ D.simple, t (D.datum.coroot i) = b i := by
  let : DivisibleBy (Additive ℂˣ) ℕ := Langlands.Topology.complexUnitsDivisibleByNat
  let : DivisibleBy (Additive ℂˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let f := D.base.flip.toWeightBasisInt.constr ℤ (fun i => b i.val)
  obtain ⟨t, ht⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property
    (corootLattice D).subtype (Submodule.subtype_injective _) f
  refine ⟨t.toAddMonoidHom, fun i hi => ?_⟩
  have h := LinearMap.congr_fun ht (D.base.flip.toWeightBasisInt ⟨i, hi⟩)
  rw [LinearMap.comp_apply, Submodule.subtype_apply, D.base.flip.coe_toWeightBasisInt_apply] at h
  exact h.trans (D.base.flip.toWeightBasisInt.constr_basis ℤ _ ⟨i, hi⟩)

variable (s s' : D.Y →+ Additive ℂˣ)

/-- Equality of the simple dual norms detects equality up to the
    ambient centre and a twist coboundary. -/
theorem norm_iff (hθ : θ.indexEquiv '' D.simple = D.simple) :
    (∀ i ∈ D.simple, s (orbitSum (D := D) θ i) = s' (orbitSum (D := D) θ i)) ↔
      ∃ α t : D.Y →+ Additive ℂˣ, (∀ y ∈ corootLattice D, α y = 0) ∧
        ∀ y, s y = α y + (t y - t (diagramTwist (D := D) θ y)) + s' y := by
  constructor
  · intro h
    let a := fun i => (s - s') (D.datum.coroot i)
    obtain ⟨b, hb⟩ := primitive θ.indexEquiv a
    obtain ⟨t, ht⟩ := extend_simple (D := D) b
    let α := s - s' - (t - t.comp (diagramTwist (D := D) θ).toAddMonoidHom)
    refine ⟨α, t, ?_, fun y => ?_⟩
    · suffices hα : α.toIntLinearMap.comp (corootLattice D).subtype = 0 from
        fun y hy => LinearMap.congr_fun hα ⟨y, hy⟩
      apply D.base.flip.toWeightBasisInt.ext
      intro i
      have hi : θ.indexEquiv i.val ∈ D.simple := hθ ▸ Set.mem_image_of_mem _ i.property
      have hp : path θ.indexEquiv a i.val (minimalPeriod θ.indexEquiv i.val) = 0 := by
        have hz : (s - s') (orbitSum (D := D) θ i.val) = 0 := sub_eq_zero.mpr (h _ i.property)
        unfold orbitSum diagramNorm at hz
        rw [map_sum] at hz
        exact (Finset.sum_congr rfl (fun n _ => congrArg (s - s')
          (iterate_coroot θ i.val n).symm)).trans hz
      rw [LinearMap.comp_apply, Submodule.subtype_apply, D.base.flip.coe_toWeightBasisInt_apply]
      change a i.val - (t (D.datum.coroot i.val) - t (θ.coweightEquiv.symm (D.datum.coroot i.val))) = 0
      rw [← coroot_indexEquiv, ht _ i.property, ht _ hi, hb _ hp, sub_self]
    · change s y = (s y - s' y - (t y - t (diagramTwist (D := D) θ y))) + _ + _
      abel
  · rintro ⟨α, t, hα, ht⟩ i _
    rw [ht, orbitSum_fixed, hα _ (orbitSum_mem θ i), sub_self, zero_add, zero_add]

end DiagramParameter
end Langlands.Endoscopy.Weighted
