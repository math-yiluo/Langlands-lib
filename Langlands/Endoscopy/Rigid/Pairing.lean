import Langlands.Endoscopy.Rigid.Abelianized

/-! # The pairing of `H¹_ab(u → W, Z → G)` with `π₀(Z(Ĝ̄)⁺)` (Kaletha 2016, Proposition 5.3,
Corollary 5.4) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

section Tori

/-- `[Ŝ̄]⁺`, the preimage in `Ŝ̄ = Hom(X_*(S̄), ℂˣ)` of `Ŝ^Γ` under the isogeny `Ŝ̄ → Ŝ`: the
complex characters of `X_*(S̄)` trivial on `I X_*(S)`, i.e. the characters of `Ȳ_+`. -/
abbrev TorusDualPlus (X : TorusObject F) :=
  Multiplicative (YbarPlus (K := K) X.q) →* ℂˣ

/-- The pairing `⟨x, ṡ⟩ = ṡ(ι⁻¹(x))` of `H¹(u → W, Z → S)` with `[Ŝ̄]⁺` defined by a family `ι` as
in Theorem 4.8 (Kaletha, Corollary 5.4 for tori), with values in `ℂˣ` (roots of unity, through
`ℚ/ℤ → ℂˣ`, `r ↦ e^{2πi r}`). -/
def torusPairing {W : UExtension F K} (iotaT : TorusFamily W) (X : TorusObject F)
    (hX : X.IsValid K) (x : SchemeRigidH1 W X.z) (s : TorusDualPlus (K := K) X) : ℂˣ :=
  s (Multiplicative.ofAdd ((iotaT X hX).symm x).val)

end Tori

section Reductive

variable {X : ReductiveObject F}

/-- `Z(Ĝ̄)⁺`, the preimage of `Z(Ĝ)^Γ` in `Z(Ĝ̄)`: a diagonalizable complex group with character
module `X_*(S̄)/(I X_*(S) + X_*(S_sc)) = π₁(Ḡ)/I π₁(G)` (Kaletha, proof of Proposition 5.3), here
its group of complex points, the characters of that module. -/
abbrev ReductiveDualPlus (hX : X.IsValid K) := Multiplicative (YbarPlusRed hX) →* ℂˣ

/-- `ṡ` lies in the identity component `Z(Ĝ̄)⁺°`: it is trivial on the torsion of the character
module. The component group `π₀(Z(Ĝ̄)⁺)` is the quotient by these elements. -/
def IsInIdentityComponent {hX : X.IsValid K} (s : ReductiveDualPlus hX) : Prop :=
  ∀ m ∈ Submodule.torsion ℤ (YbarPlusRed hX), s (Multiplicative.ofAdd m) = 1

/-- The pairing `⟨x, ṡ⟩ = ṡ(ι⁻¹(x))` of `H¹_ab(u → W, Z → G)` with `Z(Ĝ̄)⁺` defined by a family `ι`
as in Theorem 4.11 (Kaletha, Corollary 5.4, with `H¹_ab` as corrected in the author's errata),
valued in `ℂˣ`. -/
def reductivePairing {W : UExtension F K} (iota : ReductiveFamily W) (X : ReductiveObject F)
    (hX : X.IsValid K) (x : AbelianizedH1 W X.z (X.π ≫ X.d)) (s : ReductiveDualPlus hX) : ℂˣ :=
  s (Multiplicative.ofAdd ((iota X hX).symm x).val)

end Reductive

end Langlands.Endoscopy.Rigid
