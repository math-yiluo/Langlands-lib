import Langlands.LinearAlgebra.WeightedBasisFiltration
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
# Block-diagonal parts of Lie algebra automorphisms

Let `L` be a Lie algebra with a finite basis `b` and real weights `w` such that the bracket is
graded: `⁅b i, b j⁆` has weight `w i + w j`. Let `g = ℓ p` be an automorphism of `L` written as
the product of a lower unipotent unit `ℓ` (upper for the weights `-w`, with block-diagonal part
`1`) and an upper unit `p`. Then the block-diagonal part `gr p` is again a Lie algebra
endomorphism (`gr_lie_of_factorization`), fixes the vectors of weight `c` that `g` fixes
(`gr_apply_of_factorization`), and commutes with the weight-preserving endomorphisms that
commute with `g` (`gr_commute_of_factorization`).

The proof compares weight components. From `g ⁅x, y⁆ = ⁅g x, g y⁆` one gets
`p ⁅p⁻¹ x, p⁻¹ y⁆ = ℓ⁻¹ ⁅ℓ x, ℓ y⁆`. For `x`, `y` of weights `α`, `β`, the weight-`(α + β)`
component of the left side is `gr p ⁅gr p⁻¹ x, gr p⁻¹ y⁆`, and that of the right side is
`⁅x, y⁆` (`projEq_lie`).
-/

noncomputable section

set_option autoImplicit false

open Module

namespace Langlands.LinearAlgebra.WeightedBasis

open scoped Classical

variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype ι]
  (b : Basis ι K L) (w : ι → ℝ)

/-- The bracket of `supp b p` and `supp b q` lies in `S` when the brackets of the corresponding
basis vectors do. -/
theorem lie_mem_of_basis {p q : ι → Prop} {S : Submodule K L}
    (h : ∀ i j, p i → q j → ⁅b i, b j⁆ ∈ S) {x y : L} (hx : x ∈ supp b p)
    (hy : y ∈ supp b q) : ⁅x, y⁆ ∈ S := by
  have hx' : ∀ j, q j → ⁅x, b j⁆ ∈ S := fun j hj =>
    map_mem_of_basis b ((LieAlgebra.ad K L : L →ₗ[K] Module.End K L).flip (b j))
      (fun i hi => h i j hi hj) hx
  exact map_mem_of_basis b (LieAlgebra.ad K L x : Module.End K L) hx' hy

variable {b w}

/-- The bracket is graded for `b` and `w`. -/
def IsGradedBracket (b : Basis ι K L) (w : ι → ℝ) : Prop :=
  ∀ i j, ⁅b i, b j⁆ ∈ Wt b w (w i + w j)

omit [Fintype ι] in
theorem IsGradedBracket.neg (hg : IsGradedBracket b w) : IsGradedBracket b (-w) := fun i j =>
  supp_mono b (fun k hk => by simp only [Pi.neg_apply] at hk ⊢; linarith) (hg i j)

theorem IsGradedBracket.lie_mem_fgt_left (hg : IsGradedBracket b w) {α β : ℝ} {x y : L}
    (hx : x ∈ Fgt b w α) (hy : y ∈ Fge b w β) : ⁅x, y⁆ ∈ Fgt b w (α + β) :=
  lie_mem_of_basis b (fun i j hi hj => supp_mono b (fun k hk => by linarith) (hg i j)) hx hy

theorem IsGradedBracket.lie_mem_fgt_right (hg : IsGradedBracket b w) {α β : ℝ} {x y : L}
    (hx : x ∈ Fge b w α) (hy : y ∈ Fgt b w β) : ⁅x, y⁆ ∈ Fgt b w (α + β) :=
  lie_mem_of_basis b (fun i j hi hj => supp_mono b (fun k hk => by linarith) (hg i j)) hx hy

theorem IsGradedBracket.lie_mem_wt (hg : IsGradedBracket b w) {α β : ℝ} {x y : L}
    (hx : x ∈ Wt b w α) (hy : y ∈ Wt b w β) : ⁅x, y⁆ ∈ Wt b w (α + β) :=
  lie_mem_of_basis b (fun i j hi hj => supp_mono b (fun k hk => by rw [hk, hi, hj]) (hg i j))
    hx hy

omit [Fintype ι] in
theorem wt_le_fge {c : ℝ} : Wt b w c ≤ Fge b w c :=
  supp_mono b fun _ hi => le_of_eq hi.symm

/-- **Weight components of a twisted bracket.** For upper endomorphisms `T`, `S` and vectors
`x`, `y` of weights `α`, `β`, the weight-`(α + β)` component of `T ⁅S x, S y⁆` is
`gr T ⁅gr S x, gr S y⁆`. -/
theorem projEq_lie (hg : IsGradedBracket b w) {T S : Module.End K L} (hT : IsUpper b w T)
    (hS : IsUpper b w S) {α β : ℝ} {x y : L} (hx : x ∈ Wt b w α) (hy : y ∈ Wt b w β) :
    projEq b w (α + β) (T ⁅S x, S y⁆) = gr b w T ⁅gr b w S x, gr b w S y⁆ := by
  set g := gr b w S x
  set g' := gr b w S y
  set r := S x - g
  set r' := S y - g'
  have hg1 : g ∈ Wt b w α := gr_mem_wt b w S hx
  have hg2 : g' ∈ Wt b w β := gr_mem_wt b w S hy
  have hr : r ∈ Fgt b w α := hS.sub_gr_mem hx
  have hr' : r' ∈ Fgt b w β := hS.sub_gr_mem hy
  have hsplit : ⁅S x, S y⁆ = ⁅g, g'⁆ + (⁅g, r'⁆ + ⁅r, g'⁆ + ⁅r, r'⁆) := by
    have h1 : S x = g + r := by simp only [r]; abel
    have h2 : S y = g' + r' := by simp only [r']; abel
    rw [h1, h2, add_lie, lie_add, lie_add]
    abel
  have hrest : ⁅g, r'⁆ + ⁅r, g'⁆ + ⁅r, r'⁆ ∈ Fgt b w (α + β) :=
    add_mem (add_mem (hg.lie_mem_fgt_right (wt_le_fge hg1) hr')
      (hg.lie_mem_fgt_left hr (wt_le_fge hg2)))
      (hg.lie_mem_fgt_left hr (supp_mono b (fun _ hi => le_of_lt hi) hr'))
  rw [hsplit, map_add, map_add, projEq_apply T (hg.lie_mem_wt hg1 hg2),
    projEq_eq_zero b w (hT.mapsTo_fgt hrest), add_zero]

theorem gr_inv_eq_one {ℓ : (Module.End K L)ˣ} (hℓ : IsUpper b (-w) (ℓ : Module.End K L))
    (hgr : gr b w (ℓ : Module.End K L) = 1) :
    IsUpper b (-w) (↑ℓ⁻¹ : Module.End K L) ∧ gr b w (↑ℓ⁻¹ : Module.End K L) = 1 := by
  have hi := hℓ.inv
  refine ⟨hi, ?_⟩
  have := gr_mul hℓ hi
  rw [Units.mul_inv] at this
  simp only [gr_neg] at this
  rw [gr_one, hgr, one_mul] at this
  exact this.symm

theorem gr_mul_gr_inv {p : (Module.End K L)ˣ} (hp : IsUpper b w (p : Module.End K L)) :
    gr b w (p : Module.End K L) * gr b w (↑p⁻¹ : Module.End K L) = 1 ∧
      gr b w (↑p⁻¹ : Module.End K L) * gr b w (p : Module.End K L) = 1 := by
  constructor
  · rw [← gr_mul hp hp.inv, Units.mul_inv, gr_one]
  · rw [← gr_mul hp.inv hp, Units.inv_mul, gr_one]

/-- **The block-diagonal part of the upper factor of an automorphism is a Lie algebra
endomorphism.** -/
theorem gr_lie_of_factorization (hg : IsGradedBracket b w) {ℓ p : (Module.End K L)ˣ}
    (hℓ : IsUpper b (-w) (ℓ : Module.End K L)) (hℓgr : gr b w (ℓ : Module.End K L) = 1)
    (hp : IsUpper b w (p : Module.End K L))
    (hlie : ∀ x y : L, ((ℓ * p : (Module.End K L)ˣ) : Module.End K L) ⁅x, y⁆ =
      ⁅((ℓ * p : (Module.End K L)ˣ) : Module.End K L) x,
        ((ℓ * p : (Module.End K L)ˣ) : Module.End K L) y⁆) (x y : L) :
    gr b w (p : Module.End K L) ⁅x, y⁆ =
      ⁅gr b w (p : Module.End K L) x, gr b w (p : Module.End K L) y⁆ := by
  obtain ⟨hq, hqgr⟩ := gr_inv_eq_one hℓ hℓgr
  set D := gr b w (p : Module.End K L)
  set D' := gr b w (↑p⁻¹ : Module.End K L)
  obtain ⟨hDD', hD'D⟩ := gr_mul_gr_inv hp
  -- the twisted identity `p ⁅p⁻¹ x, p⁻¹ y⁆ = ℓ⁻¹ ⁅ℓ x, ℓ y⁆`
  have htw : ∀ x y : L, (p : Module.End K L) ⁅(↑p⁻¹ : Module.End K L) x, (↑p⁻¹ : Module.End K L) y⁆ =
      (↑ℓ⁻¹ : Module.End K L) ⁅(ℓ : Module.End K L) x, (ℓ : Module.End K L) y⁆ := by
    intro x y
    have h := hlie ((↑p⁻¹ : Module.End K L) x) ((↑p⁻¹ : Module.End K L) y)
    have hpp : ∀ z : L, ((ℓ * p : (Module.End K L)ˣ) : Module.End K L)
        ((↑p⁻¹ : Module.End K L) z) = (ℓ : Module.End K L) z := fun z => by
      rw [Units.val_mul, Module.End.mul_apply, ← Module.End.mul_apply (p : Module.End K L),
        Units.mul_inv, Module.End.one_apply]
    rw [hpp, hpp] at h
    rw [← h, Units.val_mul, Module.End.mul_apply, ← Module.End.mul_apply (↑ℓ⁻¹ : Module.End K L),
      Units.inv_mul, Module.End.one_apply]
  -- weight components on basis vectors
  have hbasis : ∀ i j, D ⁅D' (b i), D' (b j)⁆ = ⁅b i, b j⁆ := by
    intro i j
    have hi : b i ∈ Wt b w (w i) := basis_mem_supp b rfl
    have hj : b j ∈ Wt b w (w j) := basis_mem_supp b rfl
    have hi' : b i ∈ Wt b (-w) ((-w) i) := basis_mem_supp b rfl
    have hj' : b j ∈ Wt b (-w) ((-w) j) := basis_mem_supp b rfl
    have h1 := projEq_lie hg hp hp.inv hi hj
    have h2 := projEq_lie hg.neg hq hℓ hi' hj'
    rw [gr_neg, gr_neg, hqgr, hℓgr, Module.End.one_apply, Module.End.one_apply,
      Module.End.one_apply] at h2
    have hproj : projEq b (-w) ((-w) i + (-w) j) = projEq b w (w i + w j) :=
      proj_congr b fun k => by simp only [Pi.neg_apply]; constructor <;> intro h <;> linarith
    rw [hproj, ← htw] at h2
    rw [← h1, h2]
  -- extend by bilinearity
  have hB : ((LieAlgebra.ad K L : L →ₗ[K] Module.End K L).compl₁₂ D' D').compr₂ D =
      (LieAlgebra.ad K L : L →ₗ[K] Module.End K L) :=
    LinearMap.ext_basis b b fun i j => by
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LieHom.coe_toLinearMap,
        LieAlgebra.ad_apply]
      exact hbasis i j
  have hxy := congrArg (fun B : L →ₗ[K] L →ₗ[K] L => B (D x) (D y)) hB
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LieHom.coe_toLinearMap,
    LieAlgebra.ad_apply] at hxy
  rw [← Module.End.mul_apply D' D, ← Module.End.mul_apply D' D, hD'D, Module.End.one_apply,
    Module.End.one_apply] at hxy
  exact hxy

/-- **The block-diagonal part of the upper factor fixes the fixed vectors of weight `c`.** -/
theorem gr_apply_of_factorization {ℓ p : (Module.End K L)ˣ}
    (hℓ : IsUpper b (-w) (ℓ : Module.End K L)) (hℓgr : gr b w (ℓ : Module.End K L) = 1)
    {c : ℝ} {z : L} (hz : z ∈ Wt b w c)
    (hfix : ((ℓ * p : (Module.End K L)ˣ) : Module.End K L) z = z) :
    gr b w (p : Module.End K L) z = z := by
  obtain ⟨-, hqgr⟩ := gr_inv_eq_one hℓ hℓgr
  have hpz : (p : Module.End K L) z = (↑ℓ⁻¹ : Module.End K L) z := by
    calc (p : Module.End K L) z
        = (↑ℓ⁻¹ : Module.End K L) ((ℓ : Module.End K L) ((p : Module.End K L) z)) := by
          rw [← Module.End.mul_apply (↑ℓ⁻¹ : Module.End K L), Units.inv_mul, Module.End.one_apply]
      _ = (↑ℓ⁻¹ : Module.End K L) z := by
          rw [← Module.End.mul_apply (ℓ : Module.End K L), ← Units.val_mul, hfix]
  have hz' : z ∈ Wt b (-w) (-c) :=
    supp_mono b (fun k hk => by simp only [Pi.neg_apply] at hk ⊢; rw [hk]) hz
  have h1 := projEq_apply (b := b) (w := w) (p : Module.End K L) hz
  have h2 := projEq_apply (b := b) (w := -w) (↑ℓ⁻¹ : Module.End K L) hz'
  rw [gr_neg, hqgr, Module.End.one_apply] at h2
  have hproj : projEq b (-w) (-c) = projEq b w c :=
    proj_congr b fun k => by simp only [Pi.neg_apply, neg_inj]
  rw [hproj, ← hpz] at h2
  rw [← h1, h2]

omit [LieRing L] [LieAlgebra K L] in
/-- **The block-diagonal part of the upper factor commutes with the weight-preserving
endomorphisms commuting with `ℓ p`.** -/
theorem gr_commute_of_factorization {V : Type*} [AddCommGroup V] [Module K V] {b : Basis ι K V}
    {ℓ p : (Module.End K V)ˣ}
    (hℓ : IsUpper b (-w) (ℓ : Module.End K V)) (hℓgr : gr b w (ℓ : Module.End K V) = 1)
    (hp : IsUpper b w (p : Module.End K V)) {C : Module.End K V}
    (hC : IsUpper b w C) (hC' : IsUpper b (-w) C) (hCgr : gr b w C = C)
    (hcomm : ((ℓ * p : (Module.End K V)ˣ) : Module.End K V) * C =
      C * ((ℓ * p : (Module.End K V)ˣ) : Module.End K V)) :
    gr b w (p : Module.End K V) * C = C * gr b w (p : Module.End K V) := by
  have hq := hℓ.inv
  have hi := hp.inv
  have hqgr : gr b w (↑ℓ⁻¹ : Module.End K V) = 1 := by
    have := gr_mul hℓ hq
    rw [Units.mul_inv] at this
    simp only [gr_neg] at this
    rw [gr_one, hℓgr, one_mul] at this
    exact this.symm
  -- `p C p⁻¹ = ℓ⁻¹ C ℓ`
  have hconj : (p : Module.End K V) * C * (↑p⁻¹ : Module.End K V) =
      (↑ℓ⁻¹ : Module.End K V) * C * (ℓ : Module.End K V) := by
    have e : (p : Module.End K V) = (↑ℓ⁻¹ : Module.End K V) * ((ℓ * p : (Module.End K V)ˣ) :
        Module.End K V) := by
      rw [Units.val_mul, ← mul_assoc, Units.inv_mul, one_mul]
    have e' : (↑p⁻¹ : Module.End K V) = ((ℓ * p : (Module.End K V)ˣ)⁻¹ : (Module.End K V)ˣ) *
        (ℓ : Module.End K V) := by
      rw [mul_inv_rev, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
    rw [e, e']
    simp only [mul_assoc]
    rw [← mul_assoc ((ℓ * p : (Module.End K V)ˣ) : Module.End K V) C, hcomm, mul_assoc C,
      ← mul_assoc ((ℓ * p : (Module.End K V)ˣ) : Module.End K V), Units.mul_inv, one_mul]
  have h1 : gr b w ((p : Module.End K V) * C * (↑p⁻¹ : Module.End K V)) =
      gr b w (p : Module.End K V) * C * gr b w (↑p⁻¹ : Module.End K V) := by
    rw [gr_mul (hp.mul hC) hi, gr_mul hp hC, hCgr]
  have h2 : gr b w ((↑ℓ⁻¹ : Module.End K V) * C * (ℓ : Module.End K V)) = C := by
    rw [← gr_neg, gr_mul (hq.mul hC') hℓ, gr_mul hq hC', gr_neg, gr_neg, gr_neg, hqgr, hℓgr,
      hCgr, one_mul, mul_one]
  rw [hconj, h2] at h1
  have hpp : gr b w (↑p⁻¹ : Module.End K V) * gr b w (p : Module.End K V) = 1 := by
    rw [← gr_mul hi hp, Units.inv_mul, gr_one]
  calc gr b w (p : Module.End K V) * C
      = gr b w (p : Module.End K V) * C * (gr b w (↑p⁻¹ : Module.End K V) *
          gr b w (p : Module.End K V)) := by rw [hpp, mul_one]
    _ = C * gr b w (p : Module.End K V) := by rw [← mul_assoc, ← h1]

end Langlands.LinearAlgebra.WeightedBasis
