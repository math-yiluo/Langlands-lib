import Langlands.Algebra.CentralSimple.NumberFieldLandherrStatement

/-! # Rational representatives of everywhere locally unitarily conjugate similitudes -/

universe u

open scoped TensorProduct

namespace Langlands.CentralSimple

open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root

/-- **Rational representatives in a stable class of similitudes.** Let `E/F` be a separable
quadratic extension of a number field, `B` a finite-dimensional central division algebra over
`E` (an `F`-algebra through `E`) and `τ` an `F`-linear involution of `B` acting on `E` by the
nontrivial automorphism of `E/F`. Let `γ ∈ Bˣ` be a similitude, `τ(γ) γ = c` with `c ∈ F`.
Suppose that at every place `v` of `F` a unit `δ_v` of `F_v ⊗[F] B` is a similitude with the
same multiplier `c` and is conjugate to `1 ⊗ γ` by a unit of `F_v ⊗[F] B`, and that at all but
finitely many finite places `δ_v` is conjugate to `1 ⊗ γ` by a unitary point `u`
(`u τ_v(u) = 1`). Then some conjugate `γ' = d⁻¹ γ d` with `d ∈ Bˣ` is a similitude with
multiplier `c`, and `1 ⊗ γ'` is conjugate to `δ_v` by a unitary point of `F_v ⊗[F] B` at every
place `v`. -/
def NumberFieldUnitaryConjugateRepresentativesStatement : Prop :=
  ∀ (F E B : Type u) [Field F] [NumberField F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [DivisionRing B] [Algebra E B] [Algebra F B] [IsScalarTower F E B]
    [FiniteDimensional E B] [Algebra.IsCentral E B]
    (τ : FirstKindInvolution F B),
    (∀ e : E, τ (algebraMap E B e) = algebraMap E B (conjugation F E e)) →
    ∀ (γ : Bˣ) (c : F), τ (γ : B) * γ = algebraMap F B c →
    ∀ δ : ∀ v : Global.Place F, (Global.placeCompletion F v ⊗[F] B)ˣ,
      (∀ v : Global.Place F,
        τ.baseChange (Global.placeCompletion F v) (δ v) * (δ v : Global.placeCompletion F v ⊗[F] B) =
          algebraMap F (Global.placeCompletion F v ⊗[F] B) c) →
      (∀ v : Global.Place F, ∃ x : (Global.placeCompletion F v ⊗[F] B)ˣ,
        (δ v : Global.placeCompletion F v ⊗[F] B) =
          (x⁻¹ : (Global.placeCompletion F v ⊗[F] B)ˣ) *
            ((1 : Global.placeCompletion F v) ⊗ₜ[F] (γ : B)) * x) →
      (∀ᶠ w : Global.FinitePlace F in Filter.cofinite,
        ∃ u ∈ UnitaryPoints.unitaryPoints τ (Global.placeCompletion F (.inr w)),
          (δ (.inr w) : Global.placeCompletion F (.inr w) ⊗[F] B) =
            (u⁻¹ : (Global.placeCompletion F (.inr w) ⊗[F] B)ˣ) *
              ((1 : Global.placeCompletion F (.inr w)) ⊗ₜ[F] (γ : B)) * u) →
      ∃ d : Bˣ,
        τ ((d⁻¹ * γ * d : Bˣ) : B) * ((d⁻¹ * γ * d : Bˣ) : B) = algebraMap F B c ∧
        ∀ v : Global.Place F,
          ∃ u ∈ UnitaryPoints.unitaryPoints τ (Global.placeCompletion F v),
            (δ v : Global.placeCompletion F v ⊗[F] B) =
              (u⁻¹ : (Global.placeCompletion F v ⊗[F] B)ˣ) *
                ((1 : Global.placeCompletion F v) ⊗ₜ[F] ((d⁻¹ * γ * d : Bˣ) : B)) * u

end Langlands.CentralSimple
