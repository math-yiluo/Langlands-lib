import Langlands.Endoscopy.Classical.TitsEvenClassification
import Langlands.Endoscopy.GenericIntertwining.SplitBCParabolicsFinite

/-! # Finiteness of `P(M)` for the standard Levi subgroups of p-adic quasi-split `SO_{2m+2}`

For a standard Levi subgroup `M = M_s` of `EvenOrthogonal.MatrixModel.points m d`, the set
`parabolicsWithLevi std M` of parabolic decompositions `g (P_e, M_e, N_e) g⁻¹` with Levi factor
`M` is finite (`evenOrthogonal_parabolicsWithLevi_finite`). Read the group in the split
coordinates `ClassicalTits.Even.frame m d r hr` of a square root `r` of `d` in an algebraic
closure of `F`. If `g M_e g⁻¹ = M_s`, the classification of the rational Levi transporter
(`ClassicalTits.Even.classifies`) writes `g = j m` with `m ∈ M_e` and `j` an element read as
the Tits matrix of some signed permutation `a`. Since `m` lies in `P_e` and normalizes `N_e`,
the decomposition is `(j P_e j⁻¹, j N_e j⁻¹)`, and the frame reads injectively, so this pair
is determined by `(e, a)`. There are finitely many standard flags (`finite_standardFlag`) and
signed permutations.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General ClassicalTits
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u

/-- Over a field, there are finitely many standard flags of rank `m` for `d`: a flag is a set
of cuts and possibly a square root of `d`. -/
theorem finite_standardFlag {F : Type*} [Field F] (m : ℕ) (d : Fˣ) :
    Finite (EvenOrthogonal.StandardFlag m d) := by
  classical
  have := finite_cuts m
  have : Finite {r : F // r ^ 2 = d.val} :=
    Finite.of_injective
      (fun r : {r : F // r ^ 2 = d.val} =>
        (⟨r.val, Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots two_pos).mpr r.2)⟩ :
          {x // x ∈ (Polynomial.nthRoots 2 d.val).toFinset}))
      fun r r' h => by
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h
  exact Finite.of_injective
    (fun e : EvenOrthogonal.StandardFlag m d => (e.cuts, e.wing))
    fun e e' h => by
      cases e
      cases e'
      simp only [Prod.mk.injEq] at h
      rw [h.1, h.2]

attribute [local instance] SplitBC.padic_charZero

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- **Finiteness of `P(M)`.** For a standard Levi subgroup `M_s` of quasi-split `SO_{2m+2}`
over a p-adic field, there are finitely many parabolic decompositions with Levi factor `M_s`
that are conjugate to standard ones. -/
theorem evenOrthogonal_parabolicsWithLevi_finite {m : ℕ} {d : F.Carrierˣ}
    (s : EvenOrthogonal.StandardFlag m d) :
    (parabolicsWithLevi (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
      (EvenOrthogonal.MatrixModel.standardParabolic F s).M).Finite := by
  have := finite_standardFlag m d
  have := finite_signed (m + 1)
  set std := fun e => EvenOrthogonal.MatrixModel.standardParabolic F e
  let K := AlgebraicClosure F.Carrier
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F.Carrier K d) two_pos
  set A := Even.frame m d r hr
  have hA : A.Faithful := Even.Geometry.faithful (m := m) hr
  let T : Set (Subgroup (EvenOrthogonal.MatrixModel.points m d) ×
      Subgroup (EvenOrthogonal.MatrixModel.points m d)) :=
    ⋃ (e : EvenOrthogonal.StandardFlag m d) (a : Signed (m + 1)),
      {pr | ∃ j, A.read j = matrix .even K a ∧
        pr = (conjugateSubgroup j (std e).P, conjugateSubgroup j (std e).N)}
  have hT : T.Finite := by
    refine Set.finite_iUnion fun e => Set.finite_iUnion fun a => Set.Subsingleton.finite ?_
    rintro _ ⟨j, hj, rfl⟩ _ ⟨j', hj', rfl⟩
    rw [hA.1 (hj.trans hj'.symm)]
  refine Set.Finite.of_finite_image (f := fun Q => (Q.P, Q.N)) (hT.subset ?_) ?_
  · rintro _ ⟨Q, ⟨e, g, hM, hP, hN⟩, rfl⟩
    have hcarry : A.CarriesConnected (std e) (std s) g := by
      intro h
      change h ∈ (std e).M ⊓ ⊤ ↔ g * h * g⁻¹ ∈ (std s).M ⊓ ⊤
      rw [Subgroup.mem_inf, Subgroup.mem_inf, ← hM, mem_conjugateSubgroup]
      simp only [Subgroup.mem_top, and_true, inv_mul_cancel_left, mul_assoc, inv_mul_cancel,
        mul_one]
    obtain ⟨a, ⟨-, -, n, hn, hread⟩, -⟩ :=
      (Even.classifies F m d K r hr e s g).mp hcarry
    have hnM : n ∈ (std e).M := (Subgroup.mem_inf.mp hn).1
    refine Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨a, g * n⁻¹, ?_, ?_⟩⟩
    · rw [hA.2.2, hread, mul_assoc, ← hA.2.2, mul_inv_cancel, hA.2.1, mul_one]
    · have hnP : n ∈ (std e).P := (std e).split.levi_le hnM
      have hnN : ∀ x, n⁻¹ * x * n ∈ (std e).N ↔ x ∈ (std e).N := by
        intro x
        have hx := Subgroup.mem_normalizer_iff.mp
          ((std e).split.levi_le_normalizer ((std e).M.inv_mem hnM)) x
        rw [inv_inv] at hx
        exact hx.symm
      have hnP' : ∀ x, n⁻¹ * x * n ∈ (std e).P ↔ x ∈ (std e).P := by
        intro x
        constructor
        · intro hx
          have := (std e).P.mul_mem ((std e).P.mul_mem hnP hx) ((std e).P.inv_mem hnP)
          simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using this
        · intro hx
          exact (std e).P.mul_mem ((std e).P.mul_mem ((std e).P.inv_mem hnP) hx) hnP
      have e1 := conjugateSubgroup_mul_of_forall (j := g * n⁻¹) hnP'
      have e2 := conjugateSubgroup_mul_of_forall (j := g * n⁻¹) hnN
      rw [inv_mul_cancel_right] at e1 e2
      simp only
      rw [← hP, ← hN, e1, e2]
  · intro Q _ Q' _ h
    exact LeviParabolic.ext_of_eq (congrArg Prod.fst h) (congrArg Prod.snd h)

end Langlands.Endoscopy.GenericIntertwining
