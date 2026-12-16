import Langlands.Representation.RealReductive.VoganLieSymmetric
import Langlands.Representation.RealReductive.VoganLieDominant
import Langlands.Algebra.HarishChandra.ReductivePolynomialForm
import Langlands.Algebra.HarishChandra.SplitCartanReductive
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Symmetries of complementary weight multiplicities -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra LieAlgebra LieModule
attribute [local instance 100] LieRing.ofAssociativeRing
universe q u i k
variable {I : Type k} {J : Type i} [Fintype I] [Fintype J] {A : Type*}

/-- A transformation permutes a family with its multiplicities. -/
def PermutesFamily (s : A → A) (a : I → A) : Prop :=
  ∃ p : Equiv.Perm I, ∀ i, s (a i) = a (p i)

private theorem PermutesFamily.sum {s : A → A} {a : I → A} (h : PermutesFamily s a)
    (f : A → ℕ) : ∑ i, f (s (a i)) = ∑ i, f (a i) := by
  obtain ⟨p,hp⟩ := h
  simp only [hp]
  exact Equiv.sum_comp p (fun i => f (a i))

theorem PermutesFamily.cancel {s : A → A} {a : I → A} {b : J → A}
    (h : PermutesFamily s (Sum.elim a b)) (ha : PermutesFamily s a) : PermutesFamily s b := by
  classical
  have hc (x : A) : Fintype.card {i // s (b i) = x} = Fintype.card {i // b i = x} := by
    let f := fun y : A => if y = x then 1 else 0
    have he := h.sum f
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ha.sum f] at he
    simpa only [Fintype.card_subtype,f,Finset.sum_boole,Nat.cast_id] using Nat.add_left_cancel he
  let E := fun x => Fintype.equivOfCardEq (hc x)
  exact ⟨Equiv.ofFiberEquiv E,fun i => (Equiv.ofFiberEquiv_map E i).symm⟩

variable {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q] {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ Q} {j : Q →ₗ⁅ℂ⁆ L} {B : WeightBasis H}

/-- An adjoint weight basis in a reductive algebra admits a permutation
pairing every weight with its negative. -/
theorem negates_ad_basis [FiniteDimensional ℂ L] [HasCentralRadical ℂ L]
    (b : Module.Basis I ℂ L) (a : I → Module.Dual ℂ H) (t : H → L)
    (he : ∀ x i, ⁅t x,b i⁆ = a i x • b i) : PermutesFamily Neg.neg a := by
  classical
  obtain ⟨F,_,hF,_,hinv,_,_⟩ := exists_invariantForm_and_centerProjection (k := ℂ) (L := L)
  have hd := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hF
  rw [Matrix.det_apply'] at hd
  obtain ⟨p,_,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have h (i : I) : F (b (p i)) (b i) ≠ 0 := by
    have := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hp)) i (Finset.mem_univ _)
    rwa [LinearMap.BilinForm.toMatrix_apply] at this
  refine ⟨p,fun i => LinearMap.ext fun x => ?_⟩
  have hh := hinv (b (p i)) (t x) (b i)
  rw [← lie_skew,he,he,map_neg,map_smul,LinearMap.neg_apply,LinearMap.smul_apply,map_smul,
    smul_eq_mul,smul_eq_mul,← neg_mul] at hh
  exact (neg_eq_iff_eq_neg.mpr (mul_right_cancel₀ (h i) hh).symm)

namespace SymmetricWeightBasis
variable [FiniteDimensional ℂ Q] (S : SymmetricWeightBasis j B J)

theorem full_perm (w : rootReflectionGroup H) : PermutesFamily w.val S.weight := by
  obtain ⟨p,hp⟩ := exists_perm_weightBasis (d := (ad ℂ L).comp j) S.b S.weight
    (fun a x => S.eigen x a) S.split w
  exact ⟨p,fun a => (hp a).symm⟩

theorem complementary_perm (w : rootReflectionGroup H) : PermutesFamily w.val S.w :=
  PermutesFamily.cancel (a := B.w) (S.full_perm w) (compact_perm B S.split w)

variable [FiniteDimensional ℂ L] [HasCentralRadical ℂ L]

omit [FiniteDimensional ℂ Q] in
theorem full_neg : PermutesFamily Neg.neg S.weight :=
  negates_ad_basis S.b S.weight (fun x => j x) S.eigen

theorem complementary_neg : ∃ τ : Equiv.Perm J, ∀ i, S.w (τ i) = -S.w i := by
  let _ := S.split.hasCentralRadical
  have ha := negates_ad_basis B.b B.w (fun x => (x : Q))
    (fun x i => (mem_weightSpace _ _).mp (B.mem i) x)
  obtain ⟨τ,hτ⟩ := PermutesFamily.cancel (b := S.w) S.full_neg ha
  exact ⟨τ,fun i => (hτ i).symm⟩

end SymmetricWeightBasis
end Langlands.RealReductive.VoganLieResolution
