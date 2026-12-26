import Langlands.Endoscopy.Classical.TitsBCClassificationProof
import Langlands.Endoscopy.GenericIntertwining.LeviChambers
import Langlands.Endoscopy.GenericIntertwining.NormalizedValueConjugationProof

/-! # Finiteness of `P(M)` for the standard Levi subgroups of p-adic `Sp_{2n}` and `SO_{2n+1}`

For a standard Levi subgroup `M = M_c` of `SplitBC.points b n F`, the set
`parabolicsWithLevi std M` of parabolic decompositions `g (P_d, M_d, N_d) g⁻¹` with Levi
factor `M` is finite (`splitBC_parabolicsWithLevi_finite`). If `g M_d g⁻¹ = M_c`, the
classification of the rational Levi transporter (`ClassicalTits.BC.classification`) writes
`g = j m` with `m ∈ M_d` and `j` represented by the Tits matrix of a signed permutation
`a : Signed n`. Since `m` lies in `P_d` and normalizes `N_d`, the decomposition is
`(j P_d j⁻¹, j N_d j⁻¹)`, which is determined by the pair `(d, a)`; there are finitely many
such pairs.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General ClassicalTits
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.SplitBC.PadicPoints

universe u

/-- There are finitely many sets of cuts in rank `n`. -/
theorem finite_cuts (n : ℕ) : Finite (EvenOrthogonal.Cuts n) := by
  have h : (Set.univ : Set (EvenOrthogonal.Cuts n)).Finite := by
    refine Set.Finite.of_finite_image (f := fun c => c.ends) ?_ ?_
    · refine ((Finset.range (n + 1)).powerset.finite_toSet).subset ?_
      rintro _ ⟨c, -, rfl⟩
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
      intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (c.bounds k hk).2)
    · rintro ⟨c, _⟩ - ⟨d, _⟩ - h
      cases h
      rfl
  exact Set.finite_univ_iff.mp h

/-- There are finitely many signed permutations of `Fin n`. -/
theorem finite_signed (n : ℕ) : Finite (Signed n) :=
  Finite.of_injective (fun w : Signed n => (w.perm, w.flip)) fun _ _ h =>
    Signed.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {b : SplitBC.Family} {n : ℕ}

theorem splitBC_read_mul (g h : SplitBC.points b n F.Carrier) :
    (BC.frame F b n).read (g * h) = (BC.frame F b n).read g * (BC.frame F b n).read h := by
  cases b <;> rfl

theorem splitBC_read_one : (BC.frame F b n).read 1 = 1 := by
  cases b <;> rfl

theorem splitBC_read_injective : Function.Injective (BC.frame F b n).read := by
  cases b <;> intro g h hgh <;> exact Subtype.ext (Units.ext hgh)

/-- If `x ↦ m⁻¹ x m` preserves `L`, conjugating `L` by `j m` is conjugating it by `j`. -/
theorem conjugateSubgroup_mul_of_forall {G : Type*} [Group G] {j m : G} {L : Subgroup G}
    (hm : ∀ x, m⁻¹ * x * m ∈ L ↔ x ∈ L) :
    conjugateSubgroup (j * m) L = conjugateSubgroup j L := by
  ext y
  rw [mem_conjugateSubgroup, mem_conjugateSubgroup, ← hm (j⁻¹ * y * j)]
  simp only [mul_inv_rev, mul_assoc]

/-- **Finiteness of `P(M)`.** For a standard Levi subgroup `M_c` of `Sp_{2n}` or
`SO_{2n+1}` over a p-adic field, there are finitely many parabolic decompositions with Levi
factor `M_c` that are conjugate to standard ones. -/
theorem splitBC_parabolicsWithLevi_finite (c : EvenOrthogonal.Cuts n) :
    (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
      (SplitBC.standardParabolic (b := b) F c).M).Finite := by
  have := finite_cuts n
  have := finite_signed n
  set std := fun d => SplitBC.standardParabolic (b := b) F d
  set A := BC.frame F b n
  let T : Set (Subgroup (SplitBC.points b n F.Carrier) × Subgroup (SplitBC.points b n F.Carrier)) :=
    ⋃ (d : EvenOrthogonal.Cuts n) (a : Signed n),
      {pr | ∃ j, A.read j = matrix (BC.kind b) F.Carrier a ∧
        pr = (conjugateSubgroup j (std d).P, conjugateSubgroup j (std d).N)}
  have hT : T.Finite := by
    refine Set.finite_iUnion fun d => Set.finite_iUnion fun a => Set.Subsingleton.finite ?_
    rintro _ ⟨j, hj, rfl⟩ _ ⟨j', hj', rfl⟩
    rw [splitBC_read_injective F (hj.trans hj'.symm)]
  refine Set.Finite.of_finite_image (f := fun Q => (Q.P, Q.N)) (hT.subset ?_) ?_
  · rintro _ ⟨Q, ⟨d, g, hM, hP, hN⟩, rfl⟩
    have hcarry : A.CarriesConnected (std d) (std c) g := by
      intro h
      change h ∈ (std d).M ⊓ ⊤ ↔ g * h * g⁻¹ ∈ (std c).M ⊓ ⊤
      rw [Subgroup.mem_inf, Subgroup.mem_inf, ← hM, mem_conjugateSubgroup]
      simp only [Subgroup.mem_top, and_true, inv_mul_cancel_left, mul_assoc, inv_mul_cancel,
        mul_one]
    obtain ⟨a, ⟨-, -, m, hm, hread⟩, -⟩ :=
      ((ClassicalTits.BC.classification F b n d c).1 g).mp hcarry
    have hmM : m ∈ (std d).M := (Subgroup.mem_inf.mp hm).1
    refine Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨a, g * m⁻¹, ?_, ?_⟩⟩
    · rw [splitBC_read_mul, hread, mul_assoc, ← splitBC_read_mul, mul_inv_cancel,
        splitBC_read_one, mul_one]
    · have hmP : m ∈ (std d).P := (std d).split.levi_le hmM
      have hmN : ∀ x, m⁻¹ * x * m ∈ (std d).N ↔ x ∈ (std d).N := by
        intro x
        have hn := Subgroup.mem_normalizer_iff.mp
          ((std d).split.levi_le_normalizer ((std d).M.inv_mem hmM)) x
        rw [inv_inv] at hn
        exact hn.symm
      have hmP' : ∀ x, m⁻¹ * x * m ∈ (std d).P ↔ x ∈ (std d).P := by
        intro x
        constructor
        · intro hx
          have := (std d).P.mul_mem ((std d).P.mul_mem hmP hx) ((std d).P.inv_mem hmP)
          simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using this
        · intro hx
          exact (std d).P.mul_mem ((std d).P.mul_mem ((std d).P.inv_mem hmP) hx) hmP
      have e1 := conjugateSubgroup_mul_of_forall (j := g * m⁻¹) hmP'
      have e2 := conjugateSubgroup_mul_of_forall (j := g * m⁻¹) hmN
      rw [inv_mul_cancel_right] at e1 e2
      simp only
      rw [← hP, ← hN, e1, e2]
  · intro Q _ Q' _ h
    exact LeviParabolic.ext_of_eq (congrArg Prod.fst h) (congrArg Prod.snd h)

end Langlands.Endoscopy.GenericIntertwining
