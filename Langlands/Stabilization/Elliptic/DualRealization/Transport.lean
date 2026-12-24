import Langlands.Stabilization.Elliptic.DualModel

/-! # Transport of dual groups, Galois lifts and dual roots along a matrix conjugation -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.DualRealization

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Multiplicative
open scoped Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section LGroup

variable {W : Type*} [Group W] {n : ℕ} {𝒢 𝒢' : Subgroup (ComplexGL n × W)}

/-- If `(x, 1)` conjugates `𝒢` onto `𝒢'`, then `(g, σ) ∈ 𝒢` exactly when
`(x g x⁻¹, σ) ∈ 𝒢'`. -/
theorem mem_conj_iff {x : ComplexGL n}
    (hx : ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) W x) • 𝒢 = 𝒢')
    (g : ComplexGL n) (σ : W) : (g, σ) ∈ 𝒢 ↔ (x * g * x⁻¹, σ) ∈ 𝒢' := by
  rw [← hx, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
  have e : (MonoidHom.inl (ComplexGL n) W x)⁻¹ * (x * g * x⁻¹, σ) *
      MonoidHom.inl (ComplexGL n) W x = (g, σ) := by
    ext
    · simp [mul_assoc]
    · simp
  rw [e]

/-- Matrix conjugation by `x` carries the dual group of `⟨n, 𝒢, c⟩` onto that of
`⟨n, 𝒢', c'⟩`. -/
theorem dual_conj_iff {c : IsConnected ((fun g => (g, (1 : W))) ⁻¹' (𝒢 : Set (ComplexGL n × W)))}
    {c' : IsConnected ((fun g => (g, (1 : W))) ⁻¹' (𝒢' : Set (ComplexGL n × W)))}
    {x : ComplexGL n}
    (hx : ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) W x) • 𝒢 = 𝒢') (g : ComplexGL n) :
    g ∈ (⟨n, 𝒢, c⟩ : MatrixLGroup W).dual ↔ x * g * x⁻¹ ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup W).dual :=
  mem_conj_iff hx g 1

end LGroup

section DualRoot

variable {F : Type} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- Entries of a conjugate of a polynomial matrix-valued function are polynomial. -/
theorem conj_entries_polynomial {n : ℕ} (A : ComplexGL n) (u : ℂ → ComplexGL n)
    (hu : ∀ i k, ∃ p : Polynomial ℂ, ∀ r, (u r).val i k = p.eval r) :
    ∀ i k, ∃ p : Polynomial ℂ, ∀ r, (A * u r * A⁻¹).val i k = p.eval r := by
  choose P hP using hu
  intro i k
  refine ⟨∑ a, ∑ b, Polynomial.C (A.val i a * (A⁻¹).val b k) * P a b, fun r => ?_⟩
  have e : (A * u r * A⁻¹).val i k = ∑ a, ∑ b, A.val i a * (A⁻¹).val b k * (u r).val a b := by
    simp only [Units.val_mul, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hP]

/-- Dual roots are transported by a matrix conjugation that carries the first dual group into
the second and the first dual torus embedding onto the second through a lattice isomorphism. -/
theorem isDualRoot_of_conj {n : ℕ} {𝒢 𝒢' : Subgroup (ComplexGL n × Γ)}
    {c : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢 : Set (ComplexGL n × Γ)))}
    {c' : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢' : Set (ComplexGL n × Γ)))}
    (a : Choice F G) (b : Choice F H)
    (j : TorusDualPoints a →* ComplexGL n) (j' : TorusDualPoints b →* ComplexGL n)
    (A : ComplexGL n)
    (hA : ∀ g, g ∈ (⟨n, 𝒢, c⟩ : MatrixLGroup Γ).dual →
      A * g * A⁻¹ ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Γ).dual)
    (ℓ : a.lattice K ≃+ b.lattice K)
    (hℓ : ∀ z', A * j (z'.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) * A⁻¹ = j' z')
    (x : a.lattice K) (hx : IsDualRoot a ⟨n, 𝒢, c⟩ j x) :
    IsDualRoot b ⟨n, 𝒢', c'⟩ j' (ℓ x) := by
  obtain ⟨hx0, u, hinj, hadd, hmem, hpoly, hact⟩ := hx
  refine ⟨fun h => hx0 (ℓ.injective (h.trans ℓ.map_zero.symm)), fun r => A * u r * A⁻¹,
    fun r s h => hinj (by simpa using h), fun r s => ?_,
    fun r => hA _ (hmem r), conj_entries_polynomial A u hpoly, fun z r => ?_⟩
  · show A * u (r + s) * A⁻¹ = (A * u r * A⁻¹) * (A * u s * A⁻¹)
    rw [hadd]
    group
  · show _ = A * u ((z (ofAdd (ℓ x)) : ℂ) * r) * A⁻¹
    rw [← hℓ z]
    have h := hact (z.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) r
    have hz : (z.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) (ofAdd x) =
        z (ofAdd (ℓ x)) := rfl
    rw [hz] at h
    rw [← h]
    group

/-- The inverse transport relation of a conjugation between dual torus embeddings. -/
theorem conj_symm {n : ℕ} {X X' : Type*} [AddCommGroup X] [AddCommGroup X']
    (j : (Multiplicative X →* ℂˣ) →* ComplexGL n) (j' : (Multiplicative X' →* ℂˣ) →* ComplexGL n)
    (A : ComplexGL n) (ℓ : X ≃+ X')
    (hℓ : ∀ z', A * j (z'.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) * A⁻¹ = j' z')
    (z : Multiplicative X →* ℂˣ) :
    A⁻¹ * j' (z.comp (AddMonoidHom.toMultiplicative ℓ.symm.toAddMonoidHom)) * A⁻¹⁻¹ = j z := by
  rw [← hℓ]
  have hz : (z.comp (AddMonoidHom.toMultiplicative ℓ.symm.toAddMonoidHom)).comp
      (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom) = z := by
    refine MonoidHom.ext fun y => ?_
    show z (ofAdd (ℓ.symm (ℓ (toAdd y)))) = z y
    rw [AddEquiv.symm_apply_apply]
    rfl
  rw [hz]
  group

/-- Dual roots correspond under a matrix conjugation carrying the first dual group onto the
second and the first dual torus embedding onto the second through a lattice isomorphism. -/
theorem isDualRoot_conj_iff {n : ℕ} {𝒢 𝒢' : Subgroup (ComplexGL n × Γ)}
    {c : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢 : Set (ComplexGL n × Γ)))}
    {c' : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢' : Set (ComplexGL n × Γ)))}
    (a : Choice F G) (b : Choice F H)
    (j : TorusDualPoints a →* ComplexGL n) (j' : TorusDualPoints b →* ComplexGL n)
    (A : ComplexGL n)
    (hA : ∀ g, g ∈ (⟨n, 𝒢, c⟩ : MatrixLGroup Γ).dual ↔
      A * g * A⁻¹ ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Γ).dual)
    (ℓ : a.lattice K ≃+ b.lattice K)
    (hℓ : ∀ z', A * j (z'.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) * A⁻¹ = j' z')
    (x : a.lattice K) :
    IsDualRoot a ⟨n, 𝒢, c⟩ j x ↔ IsDualRoot b ⟨n, 𝒢', c'⟩ j' (ℓ x) := by
  refine ⟨isDualRoot_of_conj a b j j' A (fun g => (hA g).1) ℓ hℓ x, fun h => ?_⟩
  have hA' : ∀ g, g ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Γ).dual →
      A⁻¹ * g * A⁻¹⁻¹ ∈ (⟨n, 𝒢, c⟩ : MatrixLGroup Γ).dual := by
    intro g hg
    apply (hA _).2
    simpa [mul_assoc] using hg
  have := isDualRoot_of_conj b a j' j A⁻¹ hA' ℓ.symm (conj_symm j j' A ℓ hℓ) (ℓ x) h
  simpa using this

end DualRoot

end Langlands.Stabilization.Elliptic.DualRealization
