import Langlands.Algebra.HarishChandra.CartanFixedAutomorphism
import Langlands.LinearAlgebra.CrystallographicWeightRealization
import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section

open LieAlgebra LieModule Module

namespace Langlands.Algebra.HarishChandra

variable {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [IsKilling ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [IsTriangularizable ℂ H L]

local notation "P" => IsKilling.rootSystem H

private theorem rootWeightSpace_ne_bot (i : H.root) :
    weightSpace L (⇑((P).root i)) ≠ ⊥ := by
  obtain ⟨v, hv, hne⟩ := i.1.exists_ne_zero
  have hw : v ∈ weightSpace L (⇑((P).root i)) :=
    (mem_weightSpace _ _).mpr fun h => IsKilling.lie_eq_smul_of_mem_rootSpace hv h
  intro h
  exact hne (by simpa only [h, LieSubmodule.mem_bot] using hw)

namespace CartanWeightBasis

variable (c : CartanWeightBasis H ι) (A : L ≃ₗ⁅ℂ⁆ L)

/-- The weight basis index of a given nonzero root. -/
def rootIndex (i : H.root) : ι :=
  (c.exists_index ((P).root i) ((P).ne_zero i) (rootWeightSpace_ne_bot i)).choose

@[simp]
theorem weight_rootIndex (i : H.root) : c.weight (c.rootIndex i) = (P).root i :=
  (c.exists_index ((P).root i) ((P).ne_zero i) (rootWeightSpace_ne_bot i)).choose_spec

/-- The scalar of a Cartan-fixing automorphism on a root line. -/
def automorphismRootScalar (i : H.root) : ℂ :=
  c.fixedAutomorphismEigenvalue A (c.rootIndex i)

variable (hR : CartanRootDecomposition H) (hA : ∀ h : H, A (h : L) = (h : L))

include hR hA in
theorem apply_rootSpace_of_fixes (i : H.root) {v : L} (hv : v ∈ rootSpace H i.1) :
    A v = c.automorphismRootScalar A i • v := by
  refine c.apply_weightSpace_of_fixes A hR hA (i := c.rootIndex i)
    (by rw [c.weight_rootIndex]; exact (P).ne_zero i) ?_
  rw [c.weight_rootIndex]
  exact (mem_weightSpace _ _).mpr fun h => IsKilling.lie_eq_smul_of_mem_rootSpace hv h

include hR hA in
theorem automorphismRootScalar_ne_zero (i : H.root) :
    c.automorphismRootScalar A i ≠ 0 :=
  c.fixedAutomorphismEigenvalue_ne_zero A hR hA _

private theorem opposite_root (i : H.root) :
    (P).root ((P).reflectionPerm i i) = -(P).root i := by
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]

include hR hA in
theorem automorphismRootScalar_mul_of_opposite (i : H.root) :
    c.automorphismRootScalar A i * c.automorphismRootScalar A ((P).reflectionPerm i i) = 1 :=
  c.fixedAutomorphismEigenvalue_mul_of_opposite A hR hA
    (by rw [c.weight_rootIndex]; exact (P).ne_zero i)
    (by rw [c.weight_rootIndex, c.weight_rootIndex, opposite_root])

include hR hA in
theorem automorphismRootScalar_add {i j k : H.root}
    (hk : (P).root k = (P).root i + (P).root j) :
    c.automorphismRootScalar A k =
      c.automorphismRootScalar A i * c.automorphismRootScalar A j := by
  have hk' : (k.1 : H → ℂ) = (i.1 : H → ℂ) + (j.1 : H → ℂ) :=
    congrArg (fun w : Dual ℂ H => (w : H → ℂ)) hk
  have hnonbot : rootSpace H ((i.1 : H → ℂ) + (j.1 : H → ℂ)) ≠ ⊥ := by
    rw [← hk']
    obtain ⟨v, hv, hne⟩ := k.1.exists_ne_zero
    intro h
    exact hne (by simpa only [h, LieSubmodule.mem_bot] using hv)
  obtain ⟨v, hv, w, hw, hne⟩ :=
    IsKilling.exists_mem_rootSpace_lie_ne_zero (β := j.1) (H.isNonZero_coe_root i) hnonbot
  have hb : ⁅v, w⁆ ∈ rootSpace H k.1 := by
    rw [hk']
    exact lie_mem_genWeightSpace_of_mem_genWeightSpace hv hw
  apply smul_left_injective ℂ hne
  change c.automorphismRootScalar A k • ⁅v, w⁆ =
    (c.automorphismRootScalar A i * c.automorphismRootScalar A j) • ⁅v, w⁆
  rw [← c.apply_rootSpace_of_fixes A hR hA k hb, A.map_lie,
    c.apply_rootSpace_of_fixes A hR hA i hv, c.apply_rootSpace_of_fixes A hR hA j hw,
    smul_lie, lie_smul, smul_smul]

/-- A Cartan element whose simple-root evaluations are logarithms of the
    corresponding root scalars. -/
def automorphismRootLog (b : (P).Base) : H :=
  (P).flip.toPerfPair.symm
    ((b.toWeightBasis.constr ℂ) fun i => Complex.log (c.automorphismRootScalar A i))

private theorem root_automorphismRootLog_of_mem_support (b : (P).Base)
    (i : H.root) (hi : i ∈ b.support) :
    (P).root i (c.automorphismRootLog A b) = Complex.log (c.automorphismRootScalar A i) := by
  change ((P).flip.toPerfPair (c.automorphismRootLog A b)) ((P).root i) = _
  rw [automorphismRootLog, LinearEquiv.apply_symm_apply, ← b.toWeightBasis_apply ⟨i, hi⟩]
  exact b.toWeightBasis.constr_basis ℂ _ ⟨i, hi⟩

include hR hA in
/-- The exponential of the Cartan logarithm realizes all root scalars. -/
theorem exp_root_automorphismRootLog (b : (P).Base) (i : H.root) :
    Complex.exp ((P).root i (c.automorphismRootLog A b)) = c.automorphismRootScalar A i := by
  have hpos : ∀ j, b.IsPos j →
      Complex.exp ((P).root j (c.automorphismRootLog A b)) = c.automorphismRootScalar A j := by
    intro j hj
    refine hj.induction_on_add (p := fun k =>
      Complex.exp ((P).root k (c.automorphismRootLog A b)) = c.automorphismRootScalar A k) ?_ ?_
    · intro j hj
      rw [c.root_automorphismRootLog_of_mem_support A b j hj,
        Complex.exp_log (c.automorphismRootScalar_ne_zero A hR hA j)]
    · intro j k l hl hj hk
      rw [hl, LinearMap.add_apply, Complex.exp_add, hj,
        c.root_automorphismRootLog_of_mem_support A b k hk,
        Complex.exp_log (c.automorphismRootScalar_ne_zero A hR hA k),
        c.automorphismRootScalar_add A hR hA hl]
  rcases RootPairing.Base.IsPos.or_neg b i with hi | hi
  · exact hpos i hi
  · change b.IsPos ((P).reflectionPerm i i) at hi
    have he := hpos _ hi
    have hmul := c.automorphismRootScalar_mul_of_opposite A hR hA i
    rw [← he, opposite_root, LinearMap.neg_apply, Complex.exp_neg, ← div_eq_mul_inv] at hmul
    simpa only [one_mul] using ((div_eq_iff (Complex.exp_ne_zero _)).mp hmul).symm

open Langlands.LinearAlgebra in
/-- The character of the integral weight lattice induced by the Cartan logarithm. -/
def automorphismWeightCharacter (b : (P).Base) :
    Multiplicative (Dual ℤ ((P).corootSpan ℤ)) →* ℂ where
  toFun w := Complex.exp
    (crystallographicWeightRealization (P) b w.toAdd (c.automorphismRootLog A b))
  map_one' := by simp
  map_mul' w v := by
    change Complex.exp (crystallographicWeightRealization (P) b (w.toAdd + v.toAdd)
      (c.automorphismRootLog A b)) = _
    rw [map_add, LinearMap.add_apply, Complex.exp_add]

open Langlands.LinearAlgebra in
include hR hA in
@[simp]
theorem automorphismWeightCharacter_root (b : (P).Base) (i : H.root) :
    c.automorphismWeightCharacter A b
      (Multiplicative.ofAdd ((crystallographicWeightDatum (P)).root i)) =
        c.automorphismRootScalar A i := by
  change Complex.exp (crystallographicWeightRealization (P) b
    ((crystallographicWeightDatum (P)).root i) (c.automorphismRootLog A b)) = _
  rw [crystallographicWeightRealization_root, c.exp_root_automorphismRootLog A hR hA]

end CartanWeightBasis

end Langlands.Algebra.HarishChandra
