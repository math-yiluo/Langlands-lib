import Langlands.Stabilization.Elliptic.DualModel
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Realization of isomorphisms of matrix L-groups by isomorphisms of quasi-split groups -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter
open scoped Pointwise

set_option autoImplicit false

variable {F : Type} [Field F]
local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- The isomorphism `e : H ≅ H'` realizes the matrix `x` on maximal tori: every maximal torus of
`H` is carried by `e` onto a maximal torus of `H'`, and on complex dual tori, conjugation by `x`
composed with the pullback along this restriction of `e` agrees with the dual embedding of the
image torus up to conjugation by the dual group of `H'`. -/
def TorusRealization {H H' : GroupScheme (Spec (CommRingCat.of F))} {n : ℕ}
    {𝒢 𝒢' : Subgroup (ComplexGL n × Γ)}
    {c : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢 : Set (ComplexGL n × Γ)))}
    {c' : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢' : Set (ComplexGL n × Γ)))}
    (M : DualModel F H ⟨n, 𝒢, c⟩) (M' : DualModel F H' ⟨n, 𝒢', c'⟩) (e : H ≅ H')
    (x : ComplexGL n) : Prop :=
  ∀ b : Choice F H, ∃ (d : Choice F H') (f : b.torus ≅ d.torus),
    b.inclusion ≫ e.hom = CommGroupScheme.groupHom f.hom ≫ d.inclusion ∧
    ∃ y : ComplexGL n, y ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Γ).dual ∧ ∀ z : TorusDualPoints d,
      let u : ComplexGL n := M.embed b (dualPullback b d
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f.hom) z)
      y * (x * u * x⁻¹) * y⁻¹ = M'.embed d z

/-- Let `H` and `H'` be quasi-split groups over a number field with dual models in the matrix
L-groups `𝒢` and `𝒢'` of the same degree. Every matrix `x` with `(x, 1) 𝒢 (x, 1)⁻¹ = 𝒢'` is
realized on maximal tori by an isomorphism `H ≅ H'` over `F`. -/
def DualIsomorphismRealizationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {H H' : GroupScheme (Spec (CommRingCat.of F))}
    {n : ℕ} {𝒢 𝒢' : Subgroup (ComplexGL n × Gal(AlgebraicClosure F/F))}
    {c : IsConnected ((fun g => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
      (𝒢 : Set (ComplexGL n × Gal(AlgebraicClosure F/F))))}
    {c' : IsConnected ((fun g => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
      (𝒢' : Set (ComplexGL n × Gal(AlgebraicClosure F/F))))},
    IsQuasiSplit H → IsQuasiSplit H' →
    ∀ (M : DualModel F H ⟨n, 𝒢, c⟩) (M' : DualModel F H' ⟨n, 𝒢', c'⟩) (x : ComplexGL n),
      ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) Gal(AlgebraicClosure F/F) x) • 𝒢 = 𝒢' →
      ∃ e : H ≅ H', TorusRealization M M' e x

end Langlands.Stabilization.Elliptic
