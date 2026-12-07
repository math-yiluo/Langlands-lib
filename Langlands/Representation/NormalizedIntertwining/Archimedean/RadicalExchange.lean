import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic

/-!
# Exchange of the forward and reverse radical integrals over `ℝ` and `ℂ`

For a block shape `B` of `N`, a permutation `σ` of its blocks, the Weyl representatives
`w = w_σ` and `w' = w_{σ⁻¹}` (for the shape `σB`) and `t = w' w`, `RadicalExchangeFor F` asks that the two iterated integrals `∫_K ∫ Ψ(w⁻¹ n(x) w k) dx dk` and
`∫_K ∫ Ψ(t⁻¹ n'(y) t k) dy dk` agree for every measurable `Ψ` on `GL_N(F)` that is invariant
under left translation by the common radical of the parabolic subgroups `P_B` and
`w⁻¹ P_{σB} w`, covariant under the block Levi of `B` with the modulus `commonRadicalModulus`
of that common radical, and integrable over `K` times the coordinates of `N_σ`;
`RadicalExchangeStatement` is its conjunction for `ℝ` and `ℂ`. Here `n(x)` and
`n'(y)` are the points `inversionRadical` of `N_σ` and of `N_{σ⁻¹}`. The module states the
propositions and proves nothing. See the paired Markdown.
-/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] {N : ℕ}

/-- The modulus of conjugation by the block Levi of `B` on the common radical
`U_B ∩ w_σ⁻¹ U_{σB} w_σ`: for `m = (m_1, …, m_r)` and `m'_i = m_{σ⁻¹ i}` the block Levi element
of `σB` conjugate to it, the product over the pairs `i < j` of blocks of `σB` that `σ⁻¹` keeps
in order of `‖det m'_i‖^{d n'_j} / ‖det m'_j‖^{d n'_i}`, with `n'_i` the sizes of the blocks of
`σB` and `d = dim_ℝ F`. -/
def commonRadicalModulus (B : BlockShape N) (σ : Equiv.Perm (Fin B.length)) (m : B.Levi F) : ℝ≥0 :=
  ∏ ij : {ij : (permutedShape B σ).UpperPair // σ⁻¹ ij.val.1 < σ⁻¹ ij.val.2},
    Real.toNNReal
      ((‖((m (σ⁻¹ ij.val.val.1) : Langlands.GeneralLinear (B.size (σ⁻¹ ij.val.val.1)) F) :
          Matrix (Fin (B.size (σ⁻¹ ij.val.val.1))) (Fin (B.size (σ⁻¹ ij.val.val.1))) F).det‖ ^
            Module.finrank ℝ F) ^ (permutedShape B σ).size ij.val.val.2 /
        (‖((m (σ⁻¹ ij.val.val.2) : Langlands.GeneralLinear (B.size (σ⁻¹ ij.val.val.2)) F) :
          Matrix (Fin (B.size (σ⁻¹ ij.val.val.2))) (Fin (B.size (σ⁻¹ ij.val.val.2))) F).det‖ ^
            Module.finrank ℝ F) ^ (permutedShape B σ).size ij.val.val.1)

variable (F) in
/-- **Exchange of the forward and reverse radical integrals** over an `RCLike` field `F` with its
Borel σ-algebra. For every `N`, let `μ` be an additive Haar measure on `F` and `μK` a Haar
measure on `K = unitaryCompact F N`. Let `Ψ` be a measurable function on `GL_N(F)` with
`Ψ(c g) = Ψ(g)` for every `c ∈ U_B` with `w c w⁻¹ ∈ U_{σB}`, with
`Ψ(m g) = ρ(m) Ψ(g)` for every element `m` of the block Levi of `B`, where
`ρ = commonRadicalModulus B σ`, and such that `(k, x) ↦ Ψ(w⁻¹ n(x) w k)` is integrable on
`K` times the coordinates of `N_σ`. Then
`∫_K ∫ Ψ(w⁻¹ n(x) w k) dx dk = ∫_K ∫ Ψ(t⁻¹ n'(y) t k) dy dk`. -/
def RadicalExchangeFor [MeasurableSpace F] [BorelSpace F] : Prop :=
  ∀ N : ℕ,
  letI : MeasurableSpace (Langlands.GeneralLinear N F) := borel _
  letI : MeasurableSpace (unitaryCompact F N) := borel _
  ∀ (μ : Measure F), μ.IsAddHaarMeasure →
    ∀ (μK : Measure (unitaryCompact F N)), μK.IsHaarMeasure →
    ∀ (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))
      (Ψ : Langlands.GeneralLinear N F → ℂ), Measurable Ψ →
      (∀ c ∈ B.unipotentSubgroup F,
        weylRepresentative F B σ * c * (weylRepresentative F B σ)⁻¹ ∈
          (permutedShape B σ).unipotentSubgroup F →
        ∀ g, Ψ (c * g) = Ψ g) →
      (∀ (m : B.Levi F) g,
        Ψ (B.leviEmbedding F m * g) = ((commonRadicalModulus B σ m : ℝ) : ℂ) * Ψ g) →
      Integrable (fun p : unitaryCompact F N × (InversionCoordinates B σ → F) =>
          Ψ ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ p.2 *
            weylRepresentative F B σ * p.1.val))
        (μK.prod (Measure.pi fun _ => μ)) →
      ∫ k, ∫ x, Ψ ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x *
          weylRepresentative F B σ * k.val) ∂(Measure.pi fun _ => μ) ∂μK =
        ∫ k, ∫ y, Ψ ((weylRepresentative F (permutedShape B σ) σ⁻¹ *
            weylRepresentative F B σ)⁻¹ *
          inversionRadical F (permutedShape B σ) σ⁻¹ y *
            (weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ) *
              k.val) ∂(Measure.pi fun _ => μ) ∂μK

/-- The exchange of the forward and reverse radical integrals for `GL_N(ℝ)` and `GL_N(ℂ)`. -/
def RadicalExchangeStatement : Prop :=
  RadicalExchangeFor ℝ ∧ RadicalExchangeFor ℂ

end Langlands.NormalizedIntertwining.Archimedean
