import Langlands.Stabilization.Elliptic.DualIsomorphismRealization

/-! # Inner classes of realizing isomorphisms for matrices conjugating the dual groups -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter
open scoped Pointwise

set_option autoImplicit false

/-- Let `e` realize `x` and `e'` realize `x'` on maximal tori, for dual models of quasi-split
groups `H` and `H'` over a number field in matrix L-groups `𝒢` and `𝒢'`, where `x` and `x'`
conjugate the dual group of `𝒢` onto the dual group of `𝒢'`. Then `e'` is the composite of `e`
with an inner automorphism of `H'` over the algebraic closure exactly when `x' x⁻¹` acts on the
dual group of `𝒢'` as conjugation by an element of that dual group. -/
def InnerRealizationDualStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {H H' : GroupScheme (Spec (CommRingCat.of F))}
    {n : ℕ} {𝒢 𝒢' : Subgroup (ComplexGL n × Gal(AlgebraicClosure F/F))}
    {c : IsConnected ((fun g => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
      (𝒢 : Set (ComplexGL n × Gal(AlgebraicClosure F/F))))}
    {c' : IsConnected ((fun g => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
      (𝒢' : Set (ComplexGL n × Gal(AlgebraicClosure F/F))))},
    IsQuasiSplit H → IsQuasiSplit H' →
    ∀ (M : DualModel F H ⟨n, 𝒢, c⟩) (M' : DualModel F H' ⟨n, 𝒢', c'⟩) (e e' : H ≅ H')
      (x x' : ComplexGL n),
      (∀ y : ComplexGL n,
        x * y * x⁻¹ ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual ↔
          y ∈ (⟨n, 𝒢, c⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual) →
      (∀ y : ComplexGL n,
        x' * y * x'⁻¹ ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual ↔
          y ∈ (⟨n, 𝒢, c⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual) →
      TorusRealization M M' e x → TorusRealization M M' e' x' →
      ((let BC := GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
        ∃ h : rationalPoints (BC.obj H'),
          BC.map e'.hom = BC.map e.hom ≫ ((BC.obj H').innerIso h).hom) ↔
        ∃ h ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual,
          ∀ y ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual,
            x' * x⁻¹ * y * (x' * x⁻¹)⁻¹ = h * y * h⁻¹)

end Langlands.Stabilization.Elliptic
