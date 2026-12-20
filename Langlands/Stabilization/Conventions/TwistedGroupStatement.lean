import Langlands.Stabilization.Conventions.TwistedGroup

/-! # Statements: Arthur's twisted groups and Mœglin–Waldspurger's twisted spaces

The dictionary between Arthur's twisted groups `G ⋊ θ` (*The endoscopic classification of
representations*, §3.1, p. 125, and §3.2, p. 130) and the twisted spaces of
Mœglin–Waldspurger (*Stabilisation de la formule des traces tordue*, vol. 1, I.1.1, p. 3, and
I.1.5, pp. 8–9), stated for the groups of points through `Langlands.Endoscopy.TwistedSpace`
and for endoscopic data through `Langlands.Endoscopy.Data.EndoscopicDatum`.
-/

set_option autoImplicit false

namespace Langlands.Stabilization.Conventions

open Langlands.Endoscopy Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic

universe u v w

/-- Arthur (3.1.4), p. 125: for `y₁ = x₁ ⋊ θ` and `y₂ = x₂ ⋊ θ` in `G ⋊ θ`, the quotients
`y₁⁻¹ y₂ = θ⁻¹(x₁⁻¹ x₂)` and `y₁ y₂⁻¹ = x₁ x₂⁻¹` lie in `G`. -/
def ArthurDivisionStatement : Prop :=
  ∀ (G : Type u) [Group G] (θ : G ≃* G) (x₁ x₂ : G),
    (arthurMk θ x₁).1⁻¹ * (arthurMk θ x₂).1 = SemidirectProduct.inl (θ.symm (x₁⁻¹ * x₂)) ∧
      (arthurMk θ x₁).1 * (arthurMk θ x₂).1⁻¹ = SemidirectProduct.inl (x₁ * x₂⁻¹)

/-- The automorphism `ad` of Mœglin–Waldspurger I.1.1 at Arthur's point `g ⋊ θ` is
`Int(g) ∘ θ`; at the distinguished point `θ = 1 ⋊ θ` it is `θ`. -/
def ArthurAdStatement : Prop :=
  ∀ (G : Type u) [Group G] (θ : G ≃* G) (g : G),
    (arthurTwistedGroup θ).ad (arthurMk θ g) = θ.trans (MulAut.conj g) ∧
      (arthurTwistedGroup θ).ad (arthurPoint θ) = θ

/-- Isomorphisms of twisted spaces preserve `ad`. -/
def IsoAdStatement : Prop :=
  ∀ (G : Type u) [Group G] (X : Type v) (Y : Type w) (B : TwistedSpace G X)
    (C : TwistedSpace G Y) (e : TwistedSpaceIso B C) (p : X), C.ad (e.toEquiv p) = B.ad p

/-- Mœglin–Waldspurger I.1.1, p. 3: the automorphisms `ad δ` at the points `δ` of a twisted
space form one coset of the inner automorphisms. -/
def AdChangeStatement : Prop :=
  ∀ (G : Type u) [Group G] (X : Type v) (B : TwistedSpace G X) (δ δ' : X),
    ∃ c : G, B.ad δ' = (B.ad δ).trans (MulAut.conj c)

/-- A twisted space `G̃` of Mœglin–Waldspurger with a point `δ` is isomorphic to Arthur's
twisted group `G ⋊ θ` for `θ = ad δ`, by an isomorphism sending `δ` to `1 ⋊ θ`. -/
def MWToArthurStatement : Prop :=
  ∀ (G : Type u) [Group G] (X : Type v) (B : TwistedSpace G X) (δ : X),
    ∃ e : TwistedSpaceIso B (arthurTwistedGroup (B.ad δ)),
      e.toEquiv δ = arthurPoint (B.ad δ)

/-- Arthur's twisted groups `G ⋊ θ` and `G ⋊ θ'` are isomorphic exactly when `θ'` and `θ`
differ by an inner automorphism of `G`. -/
def ArthurClassificationStatement : Prop :=
  ∀ (G : Type u) [Group G] (θ θ' : G ≃* G),
    Nonempty (TwistedSpaceIso (arthurTwistedGroup θ) (arthurTwistedGroup θ')) ↔
      ∃ c : G, θ' = θ.trans (MulAut.conj c)

/-- Mœglin–Waldspurger I.1.1, p. 3 ("à torsion intérieure"): `ad δ` is inner for some point
`δ` exactly when the twisted space is isomorphic to the group `G` acting on itself. -/
def InnerTwistStatement : Prop :=
  ∀ (G : Type u) [Group G] (X : Type v) (B : TwistedSpace G X),
    (∃ (δ : X) (c : G), B.ad δ = MulAut.conj c) ↔
      Nonempty (TwistedSpaceIso B (TwistedSpace.ordinary G))

/-- The quasi-split inner form (Arthur §3.2, p. 130; Mœglin–Waldspurger I.1.2): transporting
`G ⋊ θ` along `ψ : G ≃* H` gives a twisted space over `H` whose `ad` is conjugated by `ψ`,
and which is isomorphic to `H ⋊ θ*` for `θ* = Int(g) ∘ ψ θ ψ⁻¹`. -/
def ArthurInnerFormStatement : Prop :=
  ∀ (G : Type u) [Group G] (H : Type w) [Group H] (ψ : G ≃* H),
    (∀ (X : Type v) (B : TwistedSpace G X) (p : X),
      (transport ψ B).ad p = (ψ.symm.trans (B.ad p)).trans ψ) ∧
    ∀ (θ : G ≃* G) (g : H),
      Nonempty (TwistedSpaceIso (transport ψ (arthurTwistedGroup θ))
        (arthurTwistedGroup (((ψ.symm.trans θ).trans ψ).trans (MulAut.conj g))))

/-- The trivial twist `θ = 1`: Arthur's `G ⋊ 1` is the group `G` acting on itself, with
distinguished point `1`, and `ad = 1` there. -/
def TrivialTwistStatement : Prop :=
  ∀ (G : Type u) [Group G],
    ∃ e : TwistedSpaceIso (arthurTwistedGroup (MulEquiv.refl G)) (TwistedSpace.ordinary G),
      (∀ g : G, e.toEquiv (arthurMk (MulEquiv.refl G) g) = g) ∧
        (arthurTwistedGroup (MulEquiv.refl G)).ad (arthurPoint (MulEquiv.refl G)) =
          MulEquiv.refl G ∧
        (TwistedSpace.ordinary G).ad 1 = MulEquiv.refl G

/-- Arthur's element `s ⋊ ᴸθ_ω` of the dual bitorsor (§3.2, p. 130) centralizes `y = g × w`
exactly when `s̃ = s θ̂` satisfies the condition `ad_{s̃}(g, w) = (a(w) g, w)` of
Mœglin–Waldspurger I.1.5, p. 9; on `Ĝ` itself both are the centralizer of `s̃`. -/
def ArthurDualStatement : Prop :=
  ∀ (W : Type u) [Group W] (L : Data.TwistedMatrixLGroup W) (a : W → ComplexGL L.n),
    (∀ w, a w ∈ Data.center L.toMatrixLGroup) → ∀ s ∈ L.dual,
      (∀ y : ComplexGL L.n × W, ArthurCentralizes L a s y ↔
        (s * L.twist, (1 : W)) * y * (s * L.twist, (1 : W))⁻¹ = (a y.2, (1 : W)) * y) ∧
      (a 1 = 1 → ∀ g : ComplexGL L.n, ArthurCentralizes L a s (g, 1) ↔
        s * L.twist * g = g * (s * L.twist))

/-- Every endoscopic datum `(G', 𝒢', s̃)` of `Langlands.Endoscopy.Data`, written in Arthur's
normalization: `s = s̃ θ̂⁻¹` lies in `Ĝ`, and `s ⋊ ᴸθ_ω` centralizes `𝒢'`. -/
def ArthurDatumStatement : Prop :=
  ∀ (W : Type u) [Group W] [TopologicalSpace W] (L : Data.TwistedMatrixLGroup W)
    (a : W → ComplexGL L.n) (D : Data.EndoscopicDatum L a),
    D.s * L.twist⁻¹ ∈ L.dual ∧
      ∀ y ∈ D.group, ArthurCentralizes L D.cocycle (D.s * L.twist⁻¹) y

/-- Standard endoscopy (`θ = 1`, `a = 1`): Arthur's condition is that `s` commutes with `y`. -/
def ArthurDualStandardStatement : Prop :=
  ∀ (W : Type u) [Group W] (L : MatrixLGroup W) (s : ComplexGL L.n) (y : ComplexGL L.n × W),
    ArthurCentralizes L.untwisted 1 s y ↔ (s, (1 : W)) * y = y * (s, (1 : W))

/-- The dictionary of twisted groups, twisted spaces and the dual normalization. -/
def TwistedGroupDictionary : Prop :=
  ArthurDivisionStatement.{u} ∧ ArthurAdStatement.{u} ∧ IsoAdStatement.{u, v, w} ∧
    AdChangeStatement.{u, v} ∧ MWToArthurStatement.{u, v} ∧
    ArthurClassificationStatement.{u} ∧ InnerTwistStatement.{u, v} ∧
    ArthurInnerFormStatement.{u, v, w} ∧ TrivialTwistStatement.{u} ∧
    ArthurDualStatement.{u} ∧ ArthurDatumStatement.{u} ∧ ArthurDualStandardStatement.{u}

end Langlands.Stabilization.Conventions
