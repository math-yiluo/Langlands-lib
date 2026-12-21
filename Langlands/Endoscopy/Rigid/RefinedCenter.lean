import Langlands.Endoscopy.Rigid.Pairing

/-! # The isogeny `Z(Ĝ̄)⁺ → Z(Ĝ)^Γ` behind refined endoscopic data (Kaletha 2016, §5.3) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open GroupScheme.AlgebraicFundamentalGroup

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
variable {X : ReductiveObject F}

/-- `Z(Ĝ)`, the diagonalizable complex group with character module `π₁(G)`, here its group of
complex points: the characters of `π₁(G)`. -/
abbrev ReductiveCenterDual (hX : X.IsValid K) :=
  Multiplicative (fundamentalGroup F X.G K hX.reductive) →* ℂˣ

/-- An element of `Z(Ĝ)` is fixed by `Γ`: the character is invariant under the Galois action on
`π₁(G)`. -/
def IsGaloisFixedCenter {hX : X.IsValid K} (s : ReductiveCenterDual hX) : Prop :=
  ∀ (σ : K ≃ₐ[F] K) (m : fundamentalGroup F X.G K hX.reductive),
    s (Multiplicative.ofAdd (fundamentalGroupGalois F X.G K hX.reductive σ m)) =
      s (Multiplicative.ofAdd m)

/-- `I π₁(G) ⊆ π₁(G)`: the span of the `σ m - m`. -/
def augmentationRed (hX : X.IsValid K) : Submodule ℤ (fundamentalGroup F X.G K hX.reductive) :=
  Submodule.span ℤ {x | ∃ (σ : K ≃ₐ[F] K) (m : fundamentalGroup F X.G K hX.reductive),
    x = fundamentalGroupGalois F X.G K hX.reductive σ m - m}

/-- An element of `Z(Ĝ)` lies in `Z(Ĝ)^{Γ,∘}`: it is `Γ`-fixed, so a character of `π₁(G)_Γ`, and it
is trivial on the torsion of `π₁(G)_Γ`. -/
def IsInFixedIdentityComponent {hX : X.IsValid K} (s : ReductiveCenterDual hX) : Prop :=
  IsGaloisFixedCenter s ∧
    ∀ m : fundamentalGroup F X.G K hX.reductive,
      (∃ n : ℤ, n ≠ 0 ∧ n • m ∈ augmentationRed hX) → s (Multiplicative.ofAdd m) = 1

/-- The map `π₁(G) → π₁(Ḡ)/I π₁(G)` induced by `q : G → Ḡ`. -/
def toYbarPlusRed (hX : X.IsValid K) :
    fundamentalGroup F X.G K hX.reductive →ₗ[ℤ] YbarPlusRed hX :=
  (augmentationImageRed hX).mkQ ∘ₗ
    fundamentalGroupMap F K X.G X.Gbar hX.reductive hX.reductive_bar X.q

/-- The isogeny `Z(Ĝ̄)⁺ → Z(Ĝ)` dual to `G → Ḡ`, restricted to `Z(Ĝ̄)⁺`: restriction of characters
along `π₁(G) → π₁(Ḡ)/I π₁(G)`. Its values are `Γ`-fixed (`RefinedCenterStatement`). -/
def centerImage {hX : X.IsValid K} (s : ReductiveDualPlus hX) : ReductiveCenterDual hX :=
  s.comp (AddMonoidHom.toMultiplicative (toYbarPlusRed hX).toAddMonoidHom)

/-- Two elements of `Z(Ĝ̄)⁺` have the same image in `π₀(Z(Ĝ̄)⁺)`. -/
def SameComponent {hX : X.IsValid K} (s s' : ReductiveDualPlus hX) : Prop :=
  IsInIdentityComponent (s * s'⁻¹)

end Langlands.Endoscopy.Rigid
