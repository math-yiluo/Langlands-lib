import Langlands.BaseChange.CyclicInductionParabolicLiftStatement
import Langlands.BaseChange.RelativeParabolicDiscriminant

/-!
# Statement: transfer factors of cyclic automorphic induction on a block Levi subgroup

Henniart–Lemaire, *Formules de caractères pour l'induction automorphe* (2010), 3.6 (printed
pp. 57–58), which makes precise Henniart–Herb (1995), §4.6, Lemma 1. Let `E/F` be a cyclic
extension of degree `d` of nonarchimedean local fields, `B = (m₁, …, m_r)` a block shape of `m`,
`e_a` nonzero elements of `E` with `σ₀ e_a = (-1)^{m_a(d-1)} e_a`, `h ∈ Fˣ` and
`e₀ = h e₁ ⋯ e_r`. For `γ = (γ₁, …, γ_r)` in the block Levi `M_H = ∏ GL_{m_a}(E)` of
`H = GL_m(E)` whose image in `G = GL_{md}(F)` is regular semisimple, the transfer factor of `γ`
for `e₀` is the product of the block transfer factors for the `e_a`, times `κ(h ε)` with
`ε = inductionBlockSign F B d`, after the relative discriminants of the two Levi subgroups are
taken into account:

`Δ_{e₀}(γ) · |D_{H/M_H}(γ)|_E^{1/2} = κ(h ε) · ∏_a Δ_{e_a}(γ_a) · |D_{G/M_G}(γ)|_F^{1/2}`,

where `M_G = ∏ GL_{m_a d}(F)` is the block Levi of `G` of the shape `scaledBlockShape B d` and
`γ` is read in `M_G` blockwise by `restrictionEmbedding`. This is a statement only. See the
paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear

universe u v

/-- Henniart–Lemaire (2010), 3.6: comparison of the transfer factor of cyclic automorphic
induction at a point `γ` of the block Levi `M_H` of `GL_m(E)`, regular semisimple in
`GL_{md}(F)`, with the product of the block transfer factors. With `e₀ = h e₁ ⋯ e_r`,
`Δ_{e₀}(γ) |N_{E/F} D_{H/M_H}(γ)|_F^{1/2} = κ(h ε) ∏_a Δ_{e_a}(γ_a) |D_{G/M_G}(γ)|_F^{1/2}`,
where `D_{H/M_H}` and `D_{G/M_G}` are the relative discriminants `det(1 - Ad(γ)⁻¹; 𝔤/𝔪)` of the
block Levi subgroups of shapes `B` and `scaledBlockShape B d`, the second evaluated at the
blockwise restriction `(restrictionEmbedding b m_a γ_a)_a`, and `ε = inductionBlockSign F B d`. -/
def CyclicInductionLeviTransferFactorStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d m : ℕ) (hcyc : IsCyclicAlgebra σ₀ d)
    (κ : Fˣ →* Circle), κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (B : BlockShape m) (e : Fin B.length → E),
      (∀ a, e a ≠ 0) → (∀ a, σ₀ (e a) = (-1) ^ (B.size a * (d - 1)) * e a) →
    ∀ (h : Fˣ) (e₀ : E), algebraMap F E (h : F) * ∏ a, e a = e₀ →
    ∀ γ : B.Levi E,
      JacquetLanglands.IsRegularSemisimple (restrictionEmbedding b m (B.leviEmbedding E γ)) →
      inductionTransferFactor b κ σ₀ e₀ (B.leviEmbedding E γ) *
          (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
            (Algebra.norm F (relativeParabolicDiscriminant B E γ))) : ℂ) =
        ((κ (h * inductionBlockSign F B d) : Circle) : ℂ) *
          (∏ a, inductionTransferFactor b κ σ₀ (e a) (γ a)) *
          (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
            (relativeParabolicDiscriminant (scaledBlockShape B d hcyc.pos) F
              (fun a => restrictionEmbedding b (B.size a) (γ a)))) : ℂ)

end Langlands.BaseChange
