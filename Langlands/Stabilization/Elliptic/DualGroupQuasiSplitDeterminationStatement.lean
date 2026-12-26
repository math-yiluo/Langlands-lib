import Langlands.Stabilization.Elliptic.DualModel
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Statement: a quasi-split group is determined by its L-group up to inner automorphisms -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme Endoscopy.Generic Endoscopy.Parameter

set_option autoImplicit false

/-- Let `H` and `H'` be quasi-split connected reductive groups over a number field `F`, with
dual models on matrix L-groups `𝒢` and `𝒢'` in `GL_n(ℂ) × Gal(F̄/F)` having the same dual group
`Ĝ`. Suppose that on a dense set `Ξ` of Galois elements the two L-groups act on `Ĝ` by the
same automorphism up to an inner automorphism of `Ĝ`: for `σ ∈ Ξ` there are `(g, σ) ∈ 𝒢`,
`(g', σ) ∈ 𝒢'` and `h ∈ Ĝ` such that conjugation by `g` and by `g' h` agree on `Ĝ`. Then
`H ≅ H'`.

This is a statement only; nothing is proved here. -/
def DualGroupQuasiSplitDeterminationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (H H' : GroupScheme (Spec (CommRingCat.of F))),
    IsQuasiSplit H → IsQuasiSplit H' →
    ∀ (n : ℕ) (𝒢 𝒢' : Subgroup (ComplexGL n × Gal(AlgebraicClosure F/F)))
      (c : IsConnected ((fun g : ComplexGL n => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
        (𝒢 : Set (ComplexGL n × Gal(AlgebraicClosure F/F)))))
      (c' : IsConnected ((fun g : ComplexGL n => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
        (𝒢' : Set (ComplexGL n × Gal(AlgebraicClosure F/F))))),
      DualModel F H ⟨n, 𝒢, c⟩ → DualModel F H' ⟨n, 𝒢', c'⟩ →
      (⟨n, 𝒢, c⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual =
        (⟨n, 𝒢', c'⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual →
      ∀ Ξ : Set Gal(AlgebraicClosure F/F), Dense Ξ →
        (∀ σ ∈ Ξ, ∃ g g' h : ComplexGL n, (g, σ) ∈ 𝒢 ∧ (g', σ) ∈ 𝒢' ∧
          h ∈ (⟨n, 𝒢, c⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual ∧
          ∀ y ∈ (⟨n, 𝒢, c⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual,
            g * y * g⁻¹ = (g' * h) * y * (g' * h)⁻¹) →
        Nonempty (H ≅ H')

end Langlands.Stabilization.Elliptic
