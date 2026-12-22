import Langlands.Endoscopy.Tempered.WeightContractionStatement
import Langlands.Endoscopy.Tempered.WeightFiltrationStatement

/-! # Contracting a filtered element and lifting the inverse shifts -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped _root_.Matrix

/-- Diagonal multiplication by the powers given by the axis weights. -/
def weightDiagonal {F : Type} [Field F] (E : Type) [Field E] [Algebra F E]
    {N : ℕ} (p : Fˣ) (d : Fin N → ℤ) : Matrix (Fin N) (Fin N) E :=
  Matrix.diagonal fun i => algebraMap F E ((p : F) ^ d i)

/-- In a matrix realization admitting reduction of isotropic lines, a
weight filtration and the bracket image in positive degree yield the
two algebraic conditions for averaging along orbit directions. -/
def GradedContractionStatement : Prop :=
  ∀ {F E ι : Type} [Field F] [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι]
    (G : Subgroup (Matrix ι ι E)ˣ) (Y : Submodule F (Matrix ι ι E)) [MulAction G Y]
    {H : Type} [Group H] {N r : ℕ} {τ : _root_.RingInvo E} {ε : ℤˣ}
    (B : IsotropicFlagCoordinates H E N r τ ε) (K : Subgroup H)
    (T : (ι → E) ≃ₗ[E] (Fin N → E))
    (C : Matrix ι ι E ≃ₐ[F] Matrix (Fin N) (Fin N) E)
    (M : Subring (Matrix (Fin N) (Fin N) E)) (p : Fˣ),
    (∀ (g : G) (y : Y), (g • y).val = g.val.val * y.val * (g.val⁻¹).val) →
    (∀ A v, T (A *ᵥ v) = C A *ᵥ T v) →
    B.ReducesLines K → B.B.Nondegenerate →
    (∀ z : Fin N → E, B.B z z = 0 → (∀ j : Fin N, j.val < r → z j = 0 ∧ z j.rev = 0) →
      z = 0) →
    Function.Injective (fun k : ℤ => (p : F) ^ k) →
    (∀ z ∈ M, (p : F) • z ∈ M) → (∀ k : K, (B.ρ k.val).val ∈ M) →
    (∀ d : Fin N → ℤ, (∀ i, d i.rev = -d i) →
      (∀ i, r ≤ i.val → r ≤ i.rev.val → d i = 0) →
      (∀ a, degreeProjector E d a ∈ M) ∧ ∀ k : K, ∃ g : G,
        (B.ρ k.val).val * C g.val.val = weightDiagonal E p d * (B.ρ k.val).val) →
    ∀ (W : ℤ → Submodule E (ι → E)), (⨆ i, W i) = ⊤ → iSupIndep W →
    (∀ i j, i + j ≠ 0 → ∀ x ∈ W i, ∀ y ∈ W j, B.B (T x) (T y) = 0) →
    ∀ x : Y, C x.val ∈ M → x.val ∈ weightMaps W 2 →
    (∀ z : Y, z.val ∈ weightMaps W 1 → ∃ y : Y, x.val * y.val - y.val * x.val = z.val) →
    ∃ g : G, C (p⁻¹ • g • x).val ∈ M ∧
      ∀ s : Y, C s.val ∈ M → ∃ u y : Y, C (u - g⁻¹ • s).val ∈ M ∧
        u.val = y.val * x.val - x.val * y.val

end Langlands.Endoscopy.Tempered
