import Langlands.Representation.Archimedean.WignerLemma
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Tactic.NoncommRing

/-!
# Cartan's formula and Wigner's homotopy for operators satisfying the anticommutation relations

Let `A` be a complex algebra, `L` a finite-dimensional complex Lie algebra with a basis
`(e_j)` and dual basis `(eʲ)`, and let `ε : L^* → A` and `ι : L → A` be linear maps satisfying the
canonical anticommutation relations
`ε(φ) ε(ψ) + ε(ψ) ε(φ) = 0`, `ι(x) ι(y) + ι(y) ι(x) = 0`, `ε(φ) ι(x) + ι(x) ε(φ) = φ(x)`.
(Exterior multiplication and contraction on an exterior algebra `Λ L^*` are the example.)
This file defines

* `λ(x) = ∑ₖ ε(eᵏ) ι(⁅eₖ, x⁆)`, the coadjoint action extended to `Λ L^*`;
* `d_Λ = ½ ∑ⱼ ε(eʲ) λ(eⱼ)`, the Chevalley–Eilenberg differential of `Λ L^*`;
* `d_α = ∑ⱼ α(eⱼ) ε(eʲ) + d_Λ` for a linear map `α : L → A`, the Chevalley–Eilenberg
  differential with coefficients;
* `H = ∑ₗ β(bₗ) ι(aₗ)` for a linear map `β : L → A` and a finite family `(aₗ, bₗ)`;
* `∏_{z ∈ zs} ι(e_z) ε(eᶻ)` for a list `zs` of indices,

and proves, for `α, β` commuting with all `ε(φ), ι(x)`:

* `ι(x) λ(y) - λ(y) ι(x) = ι(⁅x, y⁆)` and `λ(x) ε(φ) - ε(φ) λ(x) = ε(-φ ∘ ad x)`;
* `∏_{z ∈ zs} ι(e_z) ε(eᶻ) Y = Y` whenever `ι(e_z) Y = 0` for all `z ∈ zs`;
* Cartan's formula `ι(x) d_α + d_α ι(x) = α(x) + λ(x)`;
* Wigner's identity `d_α H + H d_α = ∑ₗ β(bₗ) α(aₗ)` when `α(x) β(y) - β(y) α(x) = β(⁅x, y⁆)`
  and the tensor `∑ₗ aₗ ⊗ bₗ` is `L`-invariant; for `α = π + τ`, `β = π - τ` with commuting Lie
  homomorphisms `π, τ` and a symmetric tensor the right side is
  `∑ₗ (π(aₗ) π(bₗ) - τ(aₗ) τ(bₗ))`;
* independence of `λ` and `d_Λ` from the basis, and their naturality under an element `U` that
  intertwines `ε, ι` with a Lie algebra automorphism of `L`;
* for matrices over a ring with an involution `σ`: the graded trace of an anticommutator
  `a b + b a`, twisted by a matrix `Θ` with `a Θ = Θ σ(a)`, is a sum of twisted commutators
  `σ(x) y - y x`.

These are the algebraic identities behind Kuga's lemma and Wigner's lemma in relative Lie algebra
cohomology (Borel and Wallach, *Continuous cohomology, discrete subgroups, and representations
of reductive groups*, 2nd ed., Theorem I.4.1 and Theorem II.2.5(iii); Vogan and Zuckerman,
*Unitary representations with non-zero cohomology*, Compositio Math. 53 (1984), Proposition 5.4),
written for operators in an arbitrary algebra so that they apply to matrices of operators.
See `CliffordWignerIdentity.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.CliffordWigner

universe uA uL uκ uμ uM

variable {A : Type uA} [Ring A] [Algebra ℂ A] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]

section Basis

variable {κ : Type uκ} [Fintype κ]

/-- Expansion of a vector in a basis: `∑ⱼ eʲ(x) eⱼ = x`. -/
theorem sum_coord_smul (e : Module.Basis κ ℂ L) (x : L) : ∑ j, e.coord j x • e j = x := by
  simpa only [Module.Basis.coord_apply] using e.sum_repr x

/-- `∑ⱼ eʲ(x) f(eⱼ) = f(x)` for a linear map `f`. -/
theorem sum_coord_smul_apply {M : Type uM} [AddCommGroup M] [Module ℂ M]
    (e : Module.Basis κ ℂ L) (f : L →ₗ[ℂ] M) (x : L) :
    ∑ j, e.coord j x • f (e j) = f x := by
  simp_rw [← map_smul, ← map_sum, sum_coord_smul]

/-- For a bilinear map `G` on `L^* × L`, the sum `∑ⱼ G(eʲ, eⱼ)` does not depend on the basis. -/
theorem sum_coord_eq_of_basis {κ' : Type*} [Fintype κ'] {M : Type uM} [AddCommGroup M]
    [Module ℂ M] (e : Module.Basis κ ℂ L) (f : Module.Basis κ' ℂ L)
    (G : Module.Dual ℂ L →ₗ[ℂ] L →ₗ[ℂ] M) :
    ∑ j, G (e.coord j) (e j) = ∑ i, G (f.coord i) (f i) := by
  calc ∑ j, G (e.coord j) (e j) = ∑ j, G (e.coord j) (∑ i, f.coord i (e j) • f i) := by
        simp_rw [sum_coord_smul]
    _ = ∑ i, G (∑ j, f.coord i (e j) • e.coord j) (f i) := by
        simp_rw [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
        rw [Finset.sum_comm]
    _ = ∑ i, G (f.coord i) (f i) := by
        simp_rw [Module.Basis.sum_dual_apply_smul_coord]

end Basis

section CAR

variable {M : Type uM} [AddCommGroup M] [Module ℂ M]
  (ext : Module.Dual ℂ M →ₗ[ℂ] A) (con : M →ₗ[ℂ] A)

/-- The canonical anticommutation relations between "exterior multiplication" operators
`ε(φ)`, `φ ∈ M^*`, and "contraction" operators `ι(x)`, `x ∈ M`. -/
structure IsCAR : Prop where
  ext_anticomm (φ ψ : Module.Dual ℂ M) : ext φ * ext ψ + ext ψ * ext φ = 0
  con_anticomm (x y : M) : con x * con y + con y * con x = 0
  ext_con (φ : Module.Dual ℂ M) (x : M) : ext φ * con x + con x * ext φ = algebraMap ℂ A (φ x)

/-- An element commuting with every `ε(φ)` and every `ι(x)`. -/
def CommutesCAR (a : A) : Prop :=
  (∀ φ : Module.Dual ℂ M, Commute a (ext φ)) ∧ ∀ x : M, Commute a (con x)

variable {ext con}

/-- The anticommutation relations are preserved by algebra homomorphisms. -/
theorem IsCAR.map {A' : Type*} [Ring A'] [Algebra ℂ A'] (h : IsCAR ext con) (f : A →ₐ[ℂ] A') :
    IsCAR (f.toLinearMap ∘ₗ ext) (f.toLinearMap ∘ₗ con) where
  ext_anticomm φ ψ := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← map_mul, ← map_add,
      h.ext_anticomm, map_zero]
  con_anticomm x y := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← map_mul, ← map_add,
      h.con_anticomm, map_zero]
  ext_con φ x := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← map_mul, ← map_add,
      h.ext_con, AlgHom.commutes]

end CAR

section Relations

variable (ext : Module.Dual ℂ L →ₗ[ℂ] A) (con : L →ₗ[ℂ] A)

variable {κ : Type uκ} [Fintype κ] (e : Module.Basis κ ℂ L)

/-- `λ(x) = ∑ₖ ε(eᵏ) ι(⁅eₖ, x⁆)`. -/
def lam : L →ₗ[ℂ] A where
  toFun x := ∑ k, ext (e.coord k) * con ⁅e k, x⁆
  map_add' x y := by simp only [lie_add, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [lie_smul, map_smul, mul_smul_comm, Finset.smul_sum, RingHom.id_apply]

/-- `d_Λ = ½ ∑ⱼ ε(eʲ) λ(eⱼ)`. -/
def dLam : A := (1 / 2 : ℂ) • ∑ j, ext (e.coord j) * lam ext con e (e j)

/-- `d_α = ∑ⱼ α(eⱼ) ε(eʲ) + d_Λ`. -/
def dOp (α : L →ₗ[ℂ] A) : A := ∑ j, α (e j) * ext (e.coord j) + dLam ext con e

/-- `H = ∑ₗ β(bₗ) ι(aₗ)`. -/
def hOp {μ : Type uμ} [Fintype μ] (β : L →ₗ[ℂ] A) (a b : μ → L) : A :=
  ∑ l, β (b l) * con (a l)

/-- The product `∏_{z ∈ zs} ι(e_z) ε(eᶻ)` over a list of indices; on `Λ L^*` it is the
projection onto the exterior algebra of the annihilator of the `e_z`, `z ∈ zs`, along the
ideal generated by the `eᶻ`. -/
def basicProj (zs : List κ) : A := (zs.map fun z => con (e z) * ext (e.coord z)).prod

variable {ext con}

theorem lam_apply (x : L) : lam ext con e x = ∑ k, ext (e.coord k) * con ⁅e k, x⁆ := rfl

theorem CommutesCAR.lam {a : A} (ha : CommutesCAR ext con a) (x : L) :
    Commute a (lam ext con e x) :=
  Commute.sum_right _ _ _ fun _ _ => (ha.1 _).mul_right (ha.2 _)

theorem CommutesCAR.dLam {a : A} (ha : CommutesCAR ext con a) :
    Commute a (dLam ext con e) :=
  (Commute.sum_right _ _ _ fun _ _ => (ha.1 _).mul_right (ha.lam e _)).smul_right _

/-- `ι(x) λ(y) - λ(y) ι(x) = ι(⁅x, y⁆)`. -/
theorem con_mul_lam_sub (h : IsCAR ext con) (x y : L) :
    con x * lam ext con e y - lam ext con e y * con x = con ⁅x, y⁆ := by
  have key : ∀ (φ : Module.Dual ℂ L) (z : L),
      con x * (ext φ * con z) - ext φ * con z * con x = φ x • con z := by
    intro φ z
    have h1 : con z * con x = -(con x * con z) := eq_neg_of_add_eq_zero_left (h.con_anticomm z x)
    have h2 : con x * ext φ = algebraMap ℂ A (φ x) - ext φ * con x :=
      eq_sub_of_add_eq' (h.ext_con φ x)
    calc con x * (ext φ * con z) - ext φ * con z * con x
        = con x * ext φ * con z - ext φ * (con z * con x) := by noncomm_ring
      _ = φ x • con z := by
        rw [h1, h2, Algebra.smul_def]
        noncomm_ring
  simp only [lam_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, key]
  calc ∑ k, e.coord k x • con ⁅e k, y⁆ = con ⁅∑ k, e.coord k x • e k, y⁆ := by
        rw [sum_lie]; simp only [smul_lie, map_sum, map_smul]
    _ = con ⁅x, y⁆ := by rw [sum_coord_smul]

/-- `λ(x) ε(φ) - ε(φ) λ(x) = ε(-φ ∘ ad x)`: `λ(x)` acts on `L^*` by the coadjoint action. -/
theorem lam_mul_ext_sub (h : IsCAR ext con) (x : L) (φ : Module.Dual ℂ L) :
    lam ext con e x * ext φ - ext φ * lam ext con e x =
      ext (-(φ ∘ₗ (LieAlgebra.ad ℂ L x : Module.End ℂ L))) := by
  have key : ∀ (ψ : Module.Dual ℂ L) (z : L),
      ext ψ * con z * ext φ - ext φ * (ext ψ * con z) = φ z • ext ψ := by
    intro ψ z
    have h1 : ext φ * ext ψ = -(ext ψ * ext φ) := eq_neg_of_add_eq_zero_left (h.ext_anticomm φ ψ)
    have h2 : con z * ext φ = algebraMap ℂ A (φ z) - ext φ * con z :=
      eq_sub_of_add_eq' (h.ext_con φ z)
    calc ext ψ * con z * ext φ - ext φ * (ext ψ * con z)
        = ext ψ * (con z * ext φ) - ext φ * ext ψ * con z := by noncomm_ring
      _ = φ z • ext ψ := by
        rw [h1, h2, Algebra.smul_def, Algebra.commutes]
        noncomm_ring
  simp only [lam_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, key]
  conv_rhs => rw [← e.sum_dual_apply_smul_coord (-(φ ∘ₗ (LieAlgebra.ad ℂ L x : Module.End ℂ L)))]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.neg_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, ← lie_skew, map_neg]

omit [Fintype κ] in
/-- If `ι(e_z) Y = 0` for all `z ∈ zs`, then `∏_{z ∈ zs} ι(e_z) ε(eᶻ) Y = Y`. -/
theorem basicProj_mul_of_con_mul (h : IsCAR ext con) (zs : List κ) {Y : A}
    (hY : ∀ z ∈ zs, con (e z) * Y = 0) : basicProj ext con e zs * Y = Y := by
  induction zs with
  | nil => simp [basicProj]
  | cons z zs ih =>
    have h1 := h.ext_con (e.coord z) (e z)
    rw [Module.Basis.coord_apply, e.repr_self, Finsupp.single_eq_same, map_one] at h1
    have hz : con (e z) * ext (e.coord z) * Y = Y := by
      calc con (e z) * ext (e.coord z) * Y = (1 - ext (e.coord z) * con (e z)) * Y := by
            rw [← h1]; noncomm_ring
        _ = Y - ext (e.coord z) * (con (e z) * Y) := by noncomm_ring
        _ = Y := by rw [hY z List.mem_cons_self, mul_zero, sub_zero]
    simp only [basicProj, List.map_cons, List.prod_cons] at ih ⊢
    rw [mul_assoc, ih (fun z' hz' => hY z' (List.mem_cons_of_mem _ hz')), hz]

/-- Cartan's formula for `d_Λ`: `ι(x) d_Λ + d_Λ ι(x) = λ(x)`. -/
theorem con_mul_dLam_add (h : IsCAR ext con) (x : L) :
    con x * dLam ext con e + dLam ext con e * con x = lam ext con e x := by
  have key : ∀ j, con x * (ext (e.coord j) * lam ext con e (e j)) +
      ext (e.coord j) * lam ext con e (e j) * con x =
      e.coord j x • lam ext con e (e j) + ext (e.coord j) * con ⁅e j, x⁆ := by
    intro j
    have h2 : con x * ext (e.coord j) = algebraMap ℂ A (e.coord j x) - ext (e.coord j) * con x :=
      eq_sub_of_add_eq' (h.ext_con _ x)
    have h3 : lam ext con e (e j) * con x = con x * lam ext con e (e j) - con ⁅x, e j⁆ := by
      rw [← con_mul_lam_sub e h x (e j)]
      abel
    calc con x * (ext (e.coord j) * lam ext con e (e j)) +
          ext (e.coord j) * lam ext con e (e j) * con x
        = con x * ext (e.coord j) * lam ext con e (e j) +
          ext (e.coord j) * (lam ext con e (e j) * con x) := by noncomm_ring
      _ = e.coord j x • lam ext con e (e j) + ext (e.coord j) * con ⁅e j, x⁆ := by
        rw [h2, h3, ← lie_skew (e j) x, map_neg, Algebra.smul_def]
        noncomm_ring
  have hsum : con x * dLam ext con e + dLam ext con e * con x =
      (1 / 2 : ℂ) • ∑ j, (con x * (ext (e.coord j) * lam ext con e (e j)) +
        ext (e.coord j) * lam ext con e (e j) * con x) := by
    simp only [dLam, mul_smul_comm, smul_mul_assoc, ← smul_add, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
  rw [hsum]
  simp only [key, Finset.sum_add_distrib, sum_coord_smul_apply]
  rw [← lam_apply, ← two_smul ℂ, smul_smul]
  norm_num

/-- Cartan's formula `ι(x) d_α + d_α ι(x) = α(x) + λ(x)`. -/
theorem con_mul_dOp_add (h : IsCAR ext con) (α : L →ₗ[ℂ] A)
    (hα : ∀ y, CommutesCAR ext con (α y)) (x : L) :
    con x * dOp ext con e α + dOp ext con e α * con x = α x + lam ext con e x := by
  have key : ∀ j, con x * (α (e j) * ext (e.coord j)) + α (e j) * ext (e.coord j) * con x =
      e.coord j x • α (e j) := by
    intro j
    have hc : con x * α (e j) = α (e j) * con x := ((hα (e j)).2 x).symm.eq
    calc con x * (α (e j) * ext (e.coord j)) + α (e j) * ext (e.coord j) * con x
        = (con x * α (e j)) * ext (e.coord j) + α (e j) * (ext (e.coord j) * con x) := by
          noncomm_ring
      _ = α (e j) * (ext (e.coord j) * con x + con x * ext (e.coord j)) := by
          rw [hc]; noncomm_ring
      _ = e.coord j x • α (e j) := by
          rw [h.ext_con, ← Algebra.commutes, ← Algebra.smul_def]
  have hsplit : con x * dOp ext con e α + dOp ext con e α * con x =
      ∑ j, (con x * (α (e j) * ext (e.coord j)) + α (e j) * ext (e.coord j) * con x) +
        (con x * dLam ext con e + dLam ext con e * con x) := by
    simp only [dOp, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
    abel
  rw [hsplit, con_mul_dLam_add e h, Finset.sum_congr rfl fun j _ => key j,
    sum_coord_smul_apply]

omit [Algebra ℂ A] in
/-- Distributing an anticommutator over `∑ⱼ fⱼ + D`. -/
theorem anticomm_sum_add {ν : Type*} [Fintype ν] (f : ν → A) (D c : A) :
    (∑ j, f j + D) * c + c * (∑ j, f j + D) = ∑ j, (f j * c + c * f j) + (D * c + c * D) := by
  simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
  abel

omit [Fintype κ] in
/-- The anticommutator of `α(eⱼ) ε(eʲ)` with `β(b) ι(a)`. -/
theorem anticomm_term (h : IsCAR ext con) {α β : L →ₗ[ℂ] A}
    (hα : ∀ y, CommutesCAR ext con (α y)) (hβ : ∀ y, CommutesCAR ext con (β y))
    (hαβ : ∀ x y, α x * β y - β y * α x = β ⁅x, y⁆) (j : κ) (a b : L) :
    α (e j) * ext (e.coord j) * (β b * con a) + β b * con a * (α (e j) * ext (e.coord j)) =
      β ⁅e j, b⁆ * ext (e.coord j) * con a + e.coord j a • (β b * α (e j)) := by
  have hεβ : ext (e.coord j) * β b = β b * ext (e.coord j) := ((hβ b).1 _).symm.eq
  have hια : con a * α (e j) = α (e j) * con a := ((hα (e j)).2 a).symm.eq
  have hιε : con a * ext (e.coord j) = algebraMap ℂ A (e.coord j a) - ext (e.coord j) * con a :=
    eq_sub_of_add_eq' (h.ext_con _ a)
  calc α (e j) * ext (e.coord j) * (β b * con a) + β b * con a * (α (e j) * ext (e.coord j))
      = α (e j) * (ext (e.coord j) * β b) * con a +
          β b * (con a * α (e j)) * ext (e.coord j) := by noncomm_ring
    _ = α (e j) * β b * ext (e.coord j) * con a +
          β b * α (e j) * (con a * ext (e.coord j)) := by
        rw [hεβ, hια]; noncomm_ring
    _ = (α (e j) * β b - β b * α (e j)) * ext (e.coord j) * con a +
          β b * α (e j) * algebraMap ℂ A (e.coord j a) := by
        rw [hιε]; noncomm_ring
    _ = β ⁅e j, b⁆ * ext (e.coord j) * con a + e.coord j a • (β b * α (e j)) := by
        rw [hαβ, ← Algebra.commutes, ← Algebra.smul_def]

/-- Wigner's identity `d_α H + H d_α = ∑ₗ β(bₗ) α(aₗ)` for an `L`-invariant tensor
`∑ₗ aₗ ⊗ bₗ`. -/
theorem dOp_mul_hOp_add (h : IsCAR ext con) {α β : L →ₗ[ℂ] A}
    (hα : ∀ y, CommutesCAR ext con (α y)) (hβ : ∀ y, CommutesCAR ext con (β y))
    (hαβ : ∀ x y, α x * β y - β y * α x = β ⁅x, y⁆) {μ : Type uμ} [Fintype μ] (a b : μ → L)
    (hinv : ∀ x : L, ∑ l, (⁅x, a l⁆ ⊗ₜ[ℂ] b l + a l ⊗ₜ[ℂ] ⁅x, b l⁆) = 0) :
    dOp ext con e α * hOp con β a b + hOp con β a b * dOp ext con e α =
      ∑ l, β (b l) * α (a l) := by
  -- the anticommutator with `d_Λ`
  have hD : ∀ l, dLam ext con e * (β (b l) * con (a l)) + β (b l) * con (a l) * dLam ext con e =
      β (b l) * lam ext con e (a l) := by
    intro l
    have hc : dLam ext con e * β (b l) = β (b l) * dLam ext con e :=
      ((hβ (b l)).dLam e).symm.eq
    calc dLam ext con e * (β (b l) * con (a l)) + β (b l) * con (a l) * dLam ext con e
        = (dLam ext con e * β (b l)) * con (a l) + β (b l) * (con (a l) * dLam ext con e) := by
          noncomm_ring
      _ = β (b l) * (con (a l) * dLam ext con e + dLam ext con e * con (a l)) := by
          rw [hc]; noncomm_ring
      _ = β (b l) * lam ext con e (a l) := by rw [con_mul_dLam_add e h]
  -- the terms cancelled by invariance of the tensor
  have hW : ∀ k, ∑ l, (β (b l) * ext (e.coord k) * con ⁅e k, a l⁆ +
      β ⁅e k, b l⁆ * ext (e.coord k) * con (a l)) = 0 := by
    intro k
    let B' : L →ₗ[ℂ] L →ₗ[ℂ] A := LinearMap.mk₂ ℂ (fun y z => β z * ext (e.coord k) * con y)
      (fun y y' z => by simp only [map_add, mul_add])
      (fun c y z => by simp only [map_smul, mul_smul_comm])
      (fun y z z' => by simp only [map_add, add_mul])
      (fun c y z => by simp only [map_smul, smul_mul_assoc])
    simpa only [B', LinearMap.mk₂_apply] using
      Langlands.Archimedean.sum_bilinear_lie_eq_zero B' hinv (e k)
  have hl : ∀ l, dOp ext con e α * (β (b l) * con (a l)) +
      β (b l) * con (a l) * dOp ext con e α =
      β (b l) * α (a l) + ∑ k, (β (b l) * ext (e.coord k) * con ⁅e k, a l⁆ +
        β ⁅e k, b l⁆ * ext (e.coord k) * con (a l)) := by
    intro l
    rw [dOp, anticomm_sum_add, hD, Finset.sum_congr rfl fun j _ => anticomm_term e h hα hβ hαβ j
      (a l) (b l), Finset.sum_add_distrib]
    simp_rw [← mul_smul_comm]
    rw [← Finset.mul_sum, sum_coord_smul_apply, lam_apply, Finset.mul_sum,
      Finset.sum_add_distrib]
    simp only [mul_assoc]
    abel
  calc dOp ext con e α * hOp con β a b + hOp con β a b * dOp ext con e α
      = ∑ l, (dOp ext con e α * (β (b l) * con (a l)) +
          β (b l) * con (a l) * dOp ext con e α) := by
        simp only [hOp, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
    _ = ∑ l, β (b l) * α (a l) := by
        rw [Finset.sum_congr rfl fun l _ => hl l, Finset.sum_add_distrib, Finset.sum_comm]
        simp only [hW, Finset.sum_const_zero, add_zero]

/-- For linear maps `π, τ` with commuting values and a symmetric tensor `∑ₗ aₗ ⊗ bₗ`,
`∑ₗ (π - τ)(bₗ) (π + τ)(aₗ) = ∑ₗ (π(aₗ) π(bₗ) - τ(aₗ) τ(bₗ))`. -/
theorem sum_sub_mul_add_eq {μ : Type uμ} [Fintype μ] (π τ : L →ₗ[ℂ] A)
    (hπτ : ∀ x y, Commute (π x) (τ y)) (a b : μ → L)
    (hsym : ∑ l, a l ⊗ₜ[ℂ] b l = ∑ l, b l ⊗ₜ[ℂ] a l) :
    ∑ l, (π (b l) - τ (b l)) * (π (a l) + τ (a l)) =
      ∑ l, (π (a l) * π (b l) - τ (a l) * τ (b l)) := by
  have hs : ∀ f g : L →ₗ[ℂ] A, ∑ l, f (b l) * g (a l) = ∑ l, f (a l) * g (b l) := by
    intro f g
    have := Langlands.Archimedean.sum_bilinear_eq_of_sum_tmul_eq
      ((LinearMap.mul ℂ A).compl₁₂ f g) hsym
    simpa only [LinearMap.compl₁₂_apply, LinearMap.mul_apply'] using this.symm
  have hππ := hs π π
  have hπτ' := hs π τ
  have hττ := hs τ τ
  have hc : ∀ l, τ (b l) * π (a l) = π (a l) * τ (b l) := fun l => ((hπτ (a l) (b l)).symm).eq
  simp only [sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hc, hππ, hπτ',
    hττ]
  abel

section Naturality

variable {κ' : Type*} [Fintype κ']

/-- `λ` does not depend on the basis. -/
theorem lam_eq_of_basis (f : Module.Basis κ' ℂ L) : lam ext con e = lam ext con f := by
  ext x
  simp only [lam_apply]
  let G : Module.Dual ℂ L →ₗ[ℂ] L →ₗ[ℂ] A := LinearMap.mk₂ ℂ (fun φ y => ext φ * con ⁅y, x⁆)
    (fun φ φ' y => by simp only [map_add, add_mul])
    (fun c φ y => by simp only [map_smul, smul_mul_assoc])
    (fun φ y y' => by simp only [add_lie, map_add, mul_add])
    (fun c φ y => by simp only [smul_lie, map_smul, mul_smul_comm])
  simpa only [G, LinearMap.mk₂_apply] using sum_coord_eq_of_basis e f G

/-- `d_Λ` does not depend on the basis. -/
theorem dLam_eq_of_basis (f : Module.Basis κ' ℂ L) : dLam ext con e = dLam ext con f := by
  simp only [dLam]
  rw [← lam_eq_of_basis e f]
  congr 1
  simpa only [LinearMap.compl₁₂_apply, LinearMap.mul_apply'] using
    sum_coord_eq_of_basis e f ((LinearMap.mul ℂ A).compl₁₂ ext (lam ext con e))

omit [Fintype κ] in
/-- The dual basis of the image basis `B eⱼ` is `eʲ ∘ B⁻¹`. -/
theorem coord_map (B : L ≃ₗ[ℂ] L) (i : κ) :
    (e.map B).coord i = e.coord i ∘ₗ (B.symm : L →ₗ[ℂ] L) := by
  refine LinearMap.ext fun x => ?_
  simp [Module.Basis.coord_apply, Module.Basis.map_repr]

variable (B : L ≃ₗ[ℂ] L) (hB : ∀ x y, B ⁅x, y⁆ = ⁅B x, B y⁆) (U : A)
  (hext : ∀ φ : Module.Dual ℂ L, U * ext φ = ext (φ ∘ₗ (B.symm : L →ₗ[ℂ] L)) * U)
  (hcon : ∀ x, U * con x = con (B x) * U)

include hB hext hcon in
/-- Naturality of `λ`: `U λ(x) = λ(B x) U`. -/
theorem mul_lam (x : L) : U * lam ext con e x = lam ext con e (B x) * U := by
  conv_rhs => rw [lam_eq_of_basis e (e.map B)]
  simp only [lam_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, hext, mul_assoc, hcon, hB, coord_map e B, Module.Basis.map_apply]
  simp only [mul_assoc]

include hB hext hcon in
/-- Naturality of `d_Λ`: `U d_Λ = d_Λ U`. -/
theorem mul_dLam : U * dLam ext con e = dLam ext con e * U := by
  have hsum := sum_coord_eq_of_basis (e.map B) e
    ((LinearMap.mul ℂ A).compl₁₂ ext (lam ext con e))
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply'] at hsum
  simp only [dLam, mul_smul_comm, smul_mul_assoc]
  congr 1
  conv_rhs => rw [← hsum]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, hext, mul_assoc, mul_lam e B hB U hext hcon, coord_map e B,
    Module.Basis.map_apply]
  simp only [mul_assoc]

include hB hext hcon in
/-- Naturality of `d_α`: if `U α(x) = α'(B x) U` then `U d_α = d_{α'} U`. -/
theorem mul_dOp (α α' : L →ₗ[ℂ] A) (hα : ∀ x, U * α x = α' (B x) * U) :
    U * dOp ext con e α = dOp ext con e α' * U := by
  have hsum := sum_coord_eq_of_basis (e.map B) e ((LinearMap.mul ℂ A).flip.compl₁₂ ext α')
  simp only [LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply'] at hsum
  simp only [dOp, mul_add, add_mul, mul_dLam e B hB U hext hcon]
  congr 1
  conv_rhs => rw [← hsum]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, hα, mul_assoc, hext, coord_map e B, Module.Basis.map_apply]
  simp only [mul_assoc]

end Naturality

end Relations

section Supertrace

/-- **Twisted supertrace of an anticommutator.** Let `σ` be an involution of a ring `R`, `γ` a
grading (`γ i a_{ij} = -a_{ij} γ j`: `a` is odd) and `Θ` a matrix with `a Θ = Θ σ(a)`. Then
`∑ᵢ γᵢ ((a b Θ)ᵢᵢ + (b a Θ)ᵢᵢ)` is minus the sum of the twisted commutators `σ(x) y - y x` with
`x = σ(a_{ij})` and `y = γⱼ (b Θ)ⱼᵢ`. -/
theorem supertrace_anticomm_eq {R : Type*} [Ring R] {n : Type*} [Fintype n] (σ : R → R)
    (hσ : ∀ r, σ (σ r) = r) (γ : n → R) (a b Θ : Matrix n n R)
    (hodd : ∀ i j, γ i * a i j = -(a i j * γ j)) (hΘ : a * Θ = Θ * a.map σ) :
    ∑ i, γ i * ((a * b * Θ) i i + (b * a * Θ) i i) =
      -∑ i, ∑ j, (σ (σ (a i j)) * (γ j * (b * Θ) j i) - γ j * (b * Θ) j i * σ (a i j)) := by
  have h1 : ∀ i, γ i * (a * b * Θ) i i = ∑ j, -(a i j * (γ j * (b * Θ) j i)) := by
    intro i
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, hodd, neg_mul, mul_assoc]
  have h2 : ∑ i, γ i * (b * a * Θ) i i = ∑ i, ∑ j, γ j * (b * Θ) j i * σ (a i j) := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_assoc, hΘ, ← Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
    simp only [Matrix.map_apply, mul_assoc]
  simp only [mul_add, Finset.sum_add_distrib, h1, h2, hσ, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  abel

end Supertrace

end Langlands.CliffordWigner
