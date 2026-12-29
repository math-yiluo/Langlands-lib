import Langlands.Ngo.Hitchin.RegularFixedIso

/-! # Character product on a cyclic subgroup -/

noncomputable section
universe u v w t e d
open Multiplicative

namespace Langlands.Ngo.Hitchin

variable {G : Type v} [Group G] [Fintype G] {I : Type w} [Fintype I]
  {L : Type t} {M : Type u} {N : Type e} [AddCommGroup M] [AddCommGroup N]
  (b : Module.Basis I ℤ N) (R : RootDatum L M N) (ρ : Representation ℤ G N)
  {A : Type d} [CommGroup A]

private theorem prod_on_stabilizer (h : G) (a : G → A) (z : A)
    (ha : ∀ g, g ∉ Subgroup.zpowers h → a g = 1)
    (hz : ∀ i : ℕ, a (h ^ i) = z) : ∏ g, a g = z ^ orderOf h := by
  classical
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun g => g ∈ Subgroup.zpowers h)]
  have h₁ (g : Subgroup.zpowers h) : a g = z := by
    obtain ⟨n, _, hn⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp g.property)
    exact (congrArg a hn.symm).trans (hz n)
  have h₂ (g : {g // g ∉ Subgroup.zpowers h}) : a g = 1 := ha _ g.property
  change (∏ g : Subgroup.zpowers h, a g) * _ = _
  simp only [h₁, h₂, Finset.prod_const, Finset.card_univ, Fintype.card_zpowers, one_pow, mul_one]

/-- Multiplication of the norms of the basis columns of a point supported
on one branch raises its equivariant character to the order of `h`. -/
theorem branch_product (h : G) (s : Module.End ℤ M) (θ : A →* A)
    (hs : s ^ orderOf h = 1) (hp : ∀ x n, R.toPerfPair (s x) (ρ h n) = R.toPerfPair x n)
    (q : Multiplicative M →* A) (hq : ∀ x, q (ofAdd (s x)) = θ (q (ofAdd x)))
    (a : I → G → A) (ha : ∀ i g, a i (h * g) = θ (a i g))
    (h₁ : ∀ i, a i 1 = q (ofAdd (R.toPerfPair.symm (b.coord i))))
    (h₂ : ∀ i g, g ∉ Subgroup.zpowers h → a i g = 1) (x : M) :
    (∏ i, ∏ g, a i g ^ R.toPerfPair x (ρ g (b i))) = q (ofAdd x) ^ orderOf h := by
  have hsur : Function.Surjective s := by
    intro y
    refine ⟨(s ^ (orderOf h - 1)) y, ?_⟩
    change (s * s ^ (orderOf h - 1)) y = y
    rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos h), hs]
    rfl
  have hbase : dualBasisHom R b (fun i => a i 1) = q :=
    dualBasis_hom_ext R b fun i => (dualBasisHom_coord R b _ i).trans (h₁ i)
  have he (j : ℕ) (y : M) :
      (∏ i, a i (h ^ j) ^ R.toPerfPair y (ρ (h ^ j) (b i))) = q (ofAdd y) := by
    induction j generalizing y with
    | zero =>
      rw [pow_zero, map_one]
      exact DFunLike.congr_fun hbase (ofAdd y)
    | succ j ih =>
      obtain ⟨z, rfl⟩ := hsur y
      simp only [pow_succ', ha, map_mul, Module.End.mul_apply, hp, hq]
      rw [← ih z, map_prod]
      simp only [map_zpow]
  rw [Finset.prod_comm]
  apply prod_on_stabilizer h _ _ _ (fun j => he j x)
  intro g hg
  exact Finset.prod_eq_one fun i _ => by rw [h₂ i g hg, one_zpow]

end Langlands.Ngo.Hitchin
