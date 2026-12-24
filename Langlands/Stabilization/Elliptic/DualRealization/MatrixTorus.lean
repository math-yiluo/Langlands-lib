import Langlands.Stabilization.StandardModel.MatrixTorusConjugacy
import Langlands.Stabilization.Elliptic.DualRealization.Algebraicity
import Mathlib.LinearAlgebra.Basis.Basic

/-! # Images of diagonalized dual tori are maximal matrix tori -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Stabilization.Elliptic.DualRealization

open Multiplicative Endoscopy.Parameter StandardModel

variable {X X' : Type*} [AddCommGroup X] [AddCommGroup X'] {n : ℕ}

/-- A complex character of a lattice with a basis is determined by its values on the basis. -/
theorem char_apply_eq_prod {r : ℕ} (b : Module.Basis (Fin r) ℤ X) (z : Multiplicative X →* ℂˣ)
    (x : X) : z (ofAdd x) = ∏ k, z (ofAdd (b k)) ^ (b.repr x k) := by
  conv_lhs => rw [← b.sum_repr x]
  rw [ofAdd_sum, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [ofAdd_zsmul, map_zpow]

/-- The complex character of a lattice with prescribed values on a basis. -/
def charOfBasis {r : ℕ} (b : Module.Basis (Fin r) ℤ X) (t : Fin r → ℂˣ) :
    Multiplicative X →* ℂˣ :=
  AddMonoidHom.toMultiplicativeLeft (b.constr ℤ (fun k => Additive.ofMul (t k))).toAddMonoidHom

theorem charOfBasis_basis {r : ℕ} (b : Module.Basis (Fin r) ℤ X) (t : Fin r → ℂˣ) (k : Fin r) :
    charOfBasis b t (ofAdd (b k)) = t k := by
  simp [charOfBasis]

/-- The image of a diagonalized embedding of the dual torus of a lattice with a basis is a
matrix torus. -/
theorem isMatrixTorus_range {r : ℕ} (b : Module.Basis (Fin r) ℤ X)
    (j : (Multiplicative X →* ℂˣ) →* ComplexGL n) (p : ComplexGL n) (w : Fin n → X)
    (hp : ∀ z, (p * j z * p⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w i)) : ℂ))) :
    IsMatrixTorus j.range := by
  refine ⟨r, p, fun i k => b.repr (w i) k, fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨z, rfl⟩
    refine ⟨fun k => z (ofAdd (b k)), ?_⟩
    rw [hp]
    congr 1
    funext i
    rw [char_apply_eq_prod b z (w i)]
  · rintro ⟨t, ht⟩
    refine ⟨charOfBasis b t, ?_⟩
    have h : p * j (charOfBasis b t) * p⁻¹ = p * g * p⁻¹ := by
      apply Units.ext
      rw [hp, ht]
      congr 1
      funext i
      rw [char_apply_eq_prod b _ (w i)]
      simp only [charOfBasis_basis]
    simpa using h

/-- Elements of a matrix torus commute. -/
theorem IsMatrixTorus.mul_comm {U : Subgroup (ComplexGL n)} (hU : IsMatrixTorus U)
    {g h : ComplexGL n} (hg : g ∈ U) (hh : h ∈ U) : g * h = h * g := by
  obtain ⟨r, p, a, hpa⟩ := hU
  obtain ⟨t, ht⟩ := (hpa g).1 hg
  obtain ⟨s, hs⟩ := (hpa h).1 hh
  have key : ∀ A B : ComplexGL n, (∃ d, A.val = Matrix.diagonal d) →
      (∃ e, B.val = Matrix.diagonal e) → A * B = B * A := by
    rintro A B ⟨d, hd⟩ ⟨e, he⟩
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hd, he, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact _root_.mul_comm _ _
  have hconj : p * (g * h) * p⁻¹ = p * (h * g) * p⁻¹ := by
    have e1 : p * (g * h) * p⁻¹ = (p * g * p⁻¹) * (p * h * p⁻¹) := by group
    have e2 : p * (h * g) * p⁻¹ = (p * h * p⁻¹) * (p * g * p⁻¹) := by group
    rw [e1, e2]
    exact key _ _ ⟨_, ht⟩ ⟨_, hs⟩
  simpa using hconj

/-- A matrix torus in `G` equal to its centralizer in `G` is a maximal torus of `G`. -/
theorem isMaximalMatrixTorus_of_centralizer {G S : Subgroup (ComplexGL n)} (hS : IsMatrixTorus S)
    (hcent : G ⊓ Subgroup.centralizer (S : Set (ComplexGL n)) = S) :
    IsMaximalMatrixTorus G S := by
  have hSG : S ≤ G := by
    rw [← hcent]
    exact inf_le_left
  refine ⟨hS, hSG, fun U hU hSU hUG => le_antisymm ?_ hSU⟩
  intro u hu
  rw [← hcent]
  refine Subgroup.mem_inf.2 ⟨hUG hu, Subgroup.mem_centralizer_iff.2 ?_⟩
  intro s hs
  exact IsMatrixTorus.mul_comm hU (hSU hs) hu

/-- Conjugation of a dual torus embedding by `x`. -/
def conjEmbed (x : ComplexGL n) (j : (Multiplicative X →* ℂˣ) →* ComplexGL n) :
    (Multiplicative X →* ℂˣ) →* ComplexGL n :=
  (MulAut.conj x).toMonoidHom.comp j

@[simp]
theorem conjEmbed_apply (x : ComplexGL n) (j : (Multiplicative X →* ℂˣ) →* ComplexGL n)
    (z : Multiplicative X →* ℂˣ) : conjEmbed x j z = x * j z * x⁻¹ :=
  rfl

theorem conjEmbed_injective (x : ComplexGL n) {j : (Multiplicative X →* ℂˣ) →* ComplexGL n}
    (hj : Function.Injective j) : Function.Injective (conjEmbed x j) := by
  intro z z' h
  apply hj
  simpa using h

theorem conjEmbed_diag (x : ComplexGL n) (j : (Multiplicative X →* ℂˣ) →* ComplexGL n)
    (p : ComplexGL n) (w : Fin n → X)
    (hp : ∀ z, (p * j z * p⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w i)) : ℂ))) :
    ∀ z, ((p * x⁻¹) * conjEmbed x j z * (p * x⁻¹)⁻¹).val =
      Matrix.diagonal (fun i => (z (ofAdd (w i)) : ℂ)) := by
  intro z
  rw [← hp z, conjEmbed_apply]
  congr 1
  group

/-- The centralizer property of a dual torus embedding is preserved by a conjugation carrying
`G` onto `G'`. -/
theorem conjEmbed_centralizer (x : ComplexGL n) (j : (Multiplicative X →* ℂˣ) →* ComplexGL n)
    {G G' : Subgroup (ComplexGL n)} (hG : ∀ g, g ∈ G ↔ x * g * x⁻¹ ∈ G')
    (hcent : G ⊓ Subgroup.centralizer (j.range : Set (ComplexGL n)) = j.range) :
    G' ⊓ Subgroup.centralizer ((conjEmbed x j).range : Set (ComplexGL n)) =
      (conjEmbed x j).range := by
  have hjG : j.range ≤ G := by
    rw [← hcent]
    exact inf_le_left
  ext u
  constructor
  · intro hu
    obtain ⟨huG, huC⟩ := Subgroup.mem_inf.1 hu
    have hv : x⁻¹ * u * x ∈ G ⊓ Subgroup.centralizer (j.range : Set (ComplexGL n)) := by
      refine Subgroup.mem_inf.2 ⟨(hG _).2 (by simpa [mul_assoc] using huG),
        Subgroup.mem_centralizer_iff.2 ?_⟩
      rintro _ ⟨z, rfl⟩
      have hc := (Subgroup.mem_centralizer_iff.1 huC) (conjEmbed x j z) ⟨z, rfl⟩
      rw [conjEmbed_apply] at hc
      calc j z * (x⁻¹ * u * x) = x⁻¹ * ((x * j z * x⁻¹) * u) * x := by group
        _ = x⁻¹ * (u * (x * j z * x⁻¹)) * x := by rw [hc]
        _ = x⁻¹ * u * x * j z := by group
    rw [hcent] at hv
    obtain ⟨z₀, hz₀⟩ := hv
    refine ⟨z₀, ?_⟩
    rw [conjEmbed_apply, hz₀]
    group
  · rintro ⟨z₀, rfl⟩
    refine Subgroup.mem_inf.2 ⟨(hG _).1 (hjG ⟨z₀, rfl⟩), Subgroup.mem_centralizer_iff.2 ?_⟩
    rintro _ ⟨z, rfl⟩
    simp only [conjEmbed_apply]
    have hcomm : j z * j z₀ = j z₀ * j z := by
      rw [← map_mul, ← map_mul]
      exact congrArg j (_root_.mul_comm z z₀)
    calc x * j z * x⁻¹ * (x * j z₀ * x⁻¹) = x * (j z * j z₀) * x⁻¹ := by group
      _ = x * (j z₀ * j z) * x⁻¹ := by rw [hcomm]
      _ = x * j z₀ * x⁻¹ * (x * j z * x⁻¹) := by group

/-- Matrix conjugations between diagonalized dual tori with the centralizer property inside
conjugate connected algebraic groups are realized, after correction by an element of the
target group, by lattice isomorphisms. -/
theorem exists_latticeEquiv_of_conj_groups (h1 : MatrixMaximalTorusConjugacyStatement)
    {G G' : Subgroup (ComplexGL n)} (hGalg : Algebraic G')
    (hGconn : IsConnected (G' : Set (ComplexGL n))) (x : ComplexGL n)
    (hG : ∀ g, g ∈ G ↔ x * g * x⁻¹ ∈ G') {r r' : ℕ}
    (b : Module.Basis (Fin r) ℤ X) (b' : Module.Basis (Fin r') ℤ X')
    (j : (Multiplicative X →* ℂˣ) →* ComplexGL n) (j' : (Multiplicative X' →* ℂˣ) →* ComplexGL n)
    (hj : Function.Injective j) (hj' : Function.Injective j')
    (p p' : ComplexGL n) (w : Fin n → X) (w' : Fin n → X')
    (hp : ∀ z, (p * j z * p⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (hp' : ∀ z, (p' * j' z * p'⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (w' i)) : ℂ)))
    (hcent : G ⊓ Subgroup.centralizer (j.range : Set (ComplexGL n)) = j.range)
    (hcent' : G' ⊓ Subgroup.centralizer (j'.range : Set (ComplexGL n)) = j'.range) :
    ∃ y ∈ G', ∃ ℓ : X ≃+ X', ∀ z',
      y * (x * j (z'.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) * x⁻¹) * y⁻¹ =
        j' z' := by
  have hS : IsMaximalMatrixTorus G' (conjEmbed x j).range :=
    isMaximalMatrixTorus_of_centralizer
      (isMatrixTorus_range b (conjEmbed x j) (p * x⁻¹) w (conjEmbed_diag x j p w hp))
      (conjEmbed_centralizer x j hG hcent)
  have hS' : IsMaximalMatrixTorus G' j'.range :=
    isMaximalMatrixTorus_of_centralizer (isMatrixTorus_range b' j' p' w' hp') hcent'
  obtain ⟨y, hy, hyS⟩ := h1 G' hGalg hGconn _ _ hS hS'
  have hA : ∀ t, t ∈ j.range ↔ (y * x) * t * (y * x)⁻¹ ∈ j'.range := by
    intro t
    have e : (y * x) * t * (y * x)⁻¹ = y * (x * t * x⁻¹) * y⁻¹ := by group
    rw [e, ← hyS]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      rw [conjEmbed_apply] at hz
      calc j z = x⁻¹ * (x * j z * x⁻¹) * x := by group
        _ = t := by rw [hz]; group
  obtain ⟨ℓ, hℓ⟩ := exists_latticeEquiv_of_conj j j' hj hj' p p' w w' hp hp' (y * x) hA
  refine ⟨y, hy, ℓ, fun z' => ?_⟩
  rw [← hℓ z']
  group

end Langlands.Stabilization.Elliptic.DualRealization
