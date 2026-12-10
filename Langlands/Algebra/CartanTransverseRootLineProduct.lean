import Langlands.Algebra.CartanTransverseDeterminant
import Langlands.LinearAlgebra.RootPairingVanishing
import Mathlib.Algebra.Lie.Weights.RootSystem

/-! # The transverse determinant as a signed root-line square -/

open Function LieAlgebra LieModule Module Submodule

noncomputable section

namespace Langlands.Algebra

open Langlands.LinearAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

local notation "P" => IsKilling.rootSystem H
local notation "rootForm" => rootLineForm (IsKilling.rootSystem H)

private def cartanRootLine (i : H.root) : RootLines P :=
  ⟨K ∙ (P).root i, i, rfl⟩

private theorem cartanRootLine_neg (i : H.root) : cartanRootLine (-i) = cartanRootLine i := by
  apply Subtype.ext
  change K ∙ (-(P).root i) = K ∙ (P).root i
  rw [← neg_one_smul K ((P).root i), span_singleton_smul_eq isUnit_neg_one]

private theorem cartanRootLine_representative (j : RootLines P) :
    cartanRootLine (rootLineRepresentative P j) = j :=
  Subtype.ext (span_rootLineRepresentative P j)

private theorem eq_or_eq_neg_of_cartanRootLine_eq {i j : H.root}
    (h : cartanRootLine i = cartanRootLine j) : i = j ∨ i = -j := by
  obtain ⟨a, _, ha⟩ := rootForm_eq_nonzero_smul_of_span_eq P (congrArg Subtype.val h)
  have ha' : (i.1 : H → K) = a • (j.1 : H → K) :=
    congrArg (fun l : H →ₗ[K] K ↦ (l : H → K)) ha
  rcases IsKilling.eq_neg_or_eq_of_eq_smul j.1 i.1 (H.isNonZero_coe_root i) a ha' with hi | hi
  · exact Or.inr (Subtype.ext hi)
  · exact Or.inl (Subtype.ext hi)

/-- The lines of roots nonzero on the parameter of the centralizer slice. -/
abbrev CartanTransverseRootLines (s : H) := { j : RootLines P // rootForm j s ≠ 0}

instance (s : H) : Fintype (CartanTransverseRootLines s) := Fintype.ofFinite _

/-- The product with one chosen representative on each transverse root line. -/
def cartanTransverseRootLineProduct (s x : H) : K :=
  ∏ j : CartanTransverseRootLines s, rootForm j.1 x

private def cartanTransverseRootLine (s : H) (i : CartanTransverseRoots s) :
    CartanTransverseRootLines s := by
  refine ⟨cartanRootLine i.1, ?_⟩
  intro hz
  change (rootLineRepresentative P (cartanRootLine i.1)).1 s = 0 at hz
  rcases eq_or_eq_neg_of_cartanRootLine_eq (cartanRootLine_representative (cartanRootLine i.1)) with
    h | h
  · rw [h] at hz
    exact i.2 hz
  · rw [h] at hz
    exact i.2 (neg_eq_zero.mp hz)

private def cartanTransverseRootsEquiv (s : H) :
    CartanTransverseRootLines s ⊕ CartanTransverseRootLines s ≃ CartanTransverseRoots s := by
  let r (j : CartanTransverseRootLines s) := rootLineRepresentative P j.1
  let pos (j : CartanTransverseRootLines s) : CartanTransverseRoots s := ⟨r j, j.2⟩
  let neg (j : CartanTransverseRootLines s) : CartanTransverseRoots s :=
    ⟨-r j, neg_ne_zero.mpr j.2⟩
  have hpos (j : CartanTransverseRootLines s) : cartanTransverseRootLine s (pos j) = j :=
    Subtype.ext (cartanRootLine_representative j.1)
  have hneg (j : CartanTransverseRootLines s) : cartanTransverseRootLine s (neg j) = j :=
    Subtype.ext ((cartanRootLine_neg (r j)).trans (cartanRootLine_representative j.1))
  have hd (j : CartanTransverseRootLines s) : pos j ≠ neg j := by
    intro h
    have hv := congrArg (fun i : CartanTransverseRoots s ↦ i.1.1 s) h
    change (r j).1 s = -((r j).1 s) at hv
    exact j.2 (CharZero.eq_neg_self_iff.mp hv)
  refine Equiv.ofBijective (Sum.elim pos neg) ⟨?_, ?_⟩
  · rintro (j | j) (k | k) h
    · change pos j = pos k at h
      exact congrArg Sum.inl (by simpa only [hpos] using congrArg (cartanTransverseRootLine s) h)
    · change pos j = neg k at h
      have h' : j = k := by simpa only [hpos, hneg] using congrArg (cartanTransverseRootLine s) h
      subst k
      exact (hd j h).elim
    · change neg j = pos k at h
      have h' : j = k := by simpa only [hpos, hneg] using congrArg (cartanTransverseRootLine s) h
      subst k
      exact (hd j h.symm).elim
    · change neg j = neg k at h
      exact congrArg Sum.inr (by simpa only [hneg] using congrArg (cartanTransverseRootLine s) h)
  · intro i
    let j := cartanTransverseRootLine s i
    have hj : cartanRootLine i.1 = cartanRootLine (r j) :=
      (cartanRootLine_representative j.1).symm
    rcases eq_or_eq_neg_of_cartanRootLine_eq hj with heq | heq
    · exact ⟨Sum.inl j, Subtype.ext heq.symm⟩
    · exact ⟨Sum.inr j, Subtype.ext heq.symm⟩

/-- The roots on each transverse line form a pair of opposites, so the
transverse determinant is a signed square. -/
theorem det_adjointCentralizerTransverseAction_cartan_eq_sq (s x : H) :
    LinearMap.det (adjointCentralizerTransverseAction (s : L)
      ⟨x, cartan_mem_adjointCentralizer s x⟩) =
      (-1 : K) ^ Fintype.card (CartanTransverseRootLines s) *
        cartanTransverseRootLineProduct s x ^ 2 := by
  classical
  rw [det_adjointCentralizerTransverseAction_cartan]
  rw [← (cartanTransverseRootsEquiv s).prod_comp (fun i : CartanTransverseRoots s ↦ i.1.1 x),
    Fintype.prod_sum_type]
  change (∏ j : CartanTransverseRootLines s, rootForm j.1 x) *
    (∏ j : CartanTransverseRootLines s, -(rootForm j.1 x)) = _
  rw [show (∏ j : CartanTransverseRootLines s, -(rootForm j.1 x)) =
      ∏ j : CartanTransverseRootLines s, (-1 : K) * rootForm j.1 x by
    simp only [neg_one_mul]]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, cartanTransverseRootLineProduct]
  ring

end Langlands.Algebra
