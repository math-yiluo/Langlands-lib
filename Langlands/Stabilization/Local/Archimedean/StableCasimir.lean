import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Basic.Complex.Basic

/-! # The stable Casimir functions of Mœglin–Waldspurger IX.2.2

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.2.2, printed
pp. 1005–1007: for a quasi-split real group `G` with inner twist, a Levi subgroup `M`, a maximal
torus `T` of `M` and `d = a_M - a_G ≥ 1`, the stable operator `Sδ^G_M(δ, Ω)` of the Casimir
element (defined by the recursion IX.2.1 (1)) is multiplication by a function `SC^G_M(δ)`. The
operator `δ^G_M(δ, Ω)` is multiplication by `C^G_M(δ)` (IX.1.7), so the recursion turns into a
recursion between functions, and the proof reduces to the identity IX.2.2 (4):
`C^G_M(δ) = ∑_s i_M(G, G'(s)) SC^{G'(s)}_M(δ)`, the sum over `s ∈ Z(M̂)^Γ / Z(Ĝ)^Γ`.

Everything is expressed through the root datum `(X, Y)` of `T` (`X = X^*(T)`, `Y = X_*(T)`), the
action `θ` of complex conjugation on `Y`, and the set `J` of roots of `M`. The complex dual torus
is `T̂ = Hom(Y, ℂˣ)`, a dual root `α̂` is the coroot `α^∨` seen as a character of `T̂`, and for a set
`R ⊇ J` of roots, `G_R` is the group with maximal torus `T` and roots `R` (for `s ∈ Z(M̂)^Γ` the
endoscopic group `G'(s)` of `G_R` is `G_{R(s)}` with `R(s) = {α ∈ R | α̂(s) = 1}`). -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Stabilization.Local.Archimedean

universe u

section Definitions

variable {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y]

/-- `Z(Ĝ_R)^Γ` inside `T̂ = Hom(Y, ℂˣ)`: the points `s` on which every dual root `α̂_i = α_i^∨`,
`i ∈ R`, is trivial and which are fixed by complex conjugation, acting by `s ↦ s ∘ θ`. For `R = J`
it is `Z(M̂)^Γ`, for `R` the set of all roots it is `Z(Ĝ)^Γ`. -/
def dualFixedCentre (P : RootDatum ι X Y) (θ : Y →+ Y) (R : Set ι) :
    Subgroup (Multiplicative Y →* ℂˣ) where
  carrier := {s | (∀ i ∈ R, s (Multiplicative.ofAdd (P.coroot i)) = 1) ∧
    ∀ y : Y, s (Multiplicative.ofAdd (θ y)) = s (Multiplicative.ofAdd y)}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun i hi => ?_, fun y => ?_⟩
    · simp [ha i hi, hb i hi]
    · simp [ha' y, hb' y]
  one_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨fun i hi => ?_, fun y => ?_⟩
    · simp [ha i hi]
    · simp [ha' y]

/-- `J` is the set of roots of a Levi subgroup `M ⊇ T`: a root belongs to `J` exactly when its
dual root has finite order on `Z(M̂)^Γ`, that is, is trivial on the identity component of
`Z(M̂)^Γ` (`M̂` is the centralizer in `Ĝ` of `(Z(M̂)^Γ)°`, equivalently `M` is the centralizer of
its split central torus `A_M`). -/
def IsLeviRootSet (P : RootDatum ι X Y) (θ : Y →+ Y) (J : Set ι) : Prop :=
  ∀ i : ι, i ∈ J ↔ ∃ n : ℕ, 0 < n ∧
    ∀ s ∈ dualFixedCentre P θ J, s (Multiplicative.ofAdd (n • P.coroot i)) = 1

/-- The roots `R(s) = {α ∈ R | α̂(s) = 1}` of the endoscopic group `G'(s)` of `G_R` attached to
`s ∈ Z(M̂)^Γ`; its dual group is the connected centralizer of `s` in `Ĝ_R`. -/
def endoscopicRootSet (P : RootDatum ι X Y) (R : Set ι) (s : Multiplicative Y →* ℂˣ) :
    Set ι :=
  {i | i ∈ R ∧ s (Multiplicative.ofAdd (P.coroot i)) = 1}

/-- MW's coefficient `i_M(G_R, G'(s))` ([II] 1.10): the inverse of the order of
`Z(Ĝ'(s))^Γ / Z(Ĝ_R)^Γ` when this group is finite (`G'(s)` elliptic), and `0` otherwise (the
index of a subgroup of infinite index is `0`). -/
def endoscopicIndex (P : RootDatum ι X Y) (θ : Y →+ Y) (R : Set ι)
    (s : Multiplicative Y →* ℂˣ) : ℚ :=
  ((dualFixedCentre P θ R).relIndex (dualFixedCentre P θ (endoscopicRootSet P R s)) : ℚ)⁻¹

/-- MW's integer `k_{Ĝ_R}(α̂_i)` (IX.2.2, p. 1005): the number of `t ∈ Z(M̂)^Γ / Z(Ĝ_R)^Γ` with
`α̂_i(t) = 1`, that is, the index of `Z(Ĝ_R)^Γ` in `{t ∈ Z(M̂)^Γ | α̂_i(t) = 1}`. When `s ↦ β₁(s)`
identifies `Z(M̂)^Γ / Z(Ĝ_R)^Γ` with `ℂˣ` and `α̂_{i,*} = ± k β_{1,*}`, this is `k`. -/
def stableRootIndex (P : RootDatum ι X Y) (θ : Y →+ Y) (J R : Set ι) (i : ι) : ℕ :=
  (dualFixedCentre P θ R).relIndex (dualFixedCentre P θ (insert i J))

/-- `a_{G_R} = dim Z(Ĝ_R)^Γ`: the rank of the character group
`X^*(Z(Ĝ_R)^Γ) = Y / (∑_{i ∈ R} ℤ α_i^∨ + (θ - 1) Y)`; it is `dim 𝔞_{G_R}`. -/
def dualSplitRank (P : RootDatum ι X Y) (θ : Y →+ Y) (R : Set ι) : ℕ :=
  Module.finrank ℤ (Y ⧸ (Submodule.span ℤ (P.coroot '' R) ⊔
    LinearMap.range (θ.toIntLinearMap - LinearMap.id)))

/-- The factor `(1 - α_i(δ))⁻¹ (1 - α_i(δ)⁻¹)⁻¹` of the Casimir functions, for `δ ∈ T(ℂ) =
Hom(X, ℂˣ)`. -/
def rootCasimirFactor (P : RootDatum ι X Y) (δ : Multiplicative X →* ℂˣ) (i : ι) : ℂ :=
  (1 - (δ (Multiplicative.ofAdd (P.root i)) : ℂ))⁻¹ *
    (1 - (δ (Multiplicative.ofAdd (P.root i)) : ℂ)⁻¹)⁻¹

/-- MW's `C^{G_R}_M(δ)` in the case of an inner twist (IX.2.2 (2), p. 1005): if
`d = a_M - a_{G_R} = 1`, `-∑_{α ∈ R ∖ J} |α|_{A_M}| (1 - α(δ))⁻¹ (1 - α(δ)⁻¹)⁻¹`, and `0`
otherwise. Here `|α|_{A_M}| = |H(α)|` for an element `H` of `𝔞_T = Hom(X, ℝ)`; MW's normalization is
`H` a unit vector of `𝔞_M` orthogonal to `𝔞_{G_R}`. -/
def innerCasimirFunction (P : RootDatum ι X Y) (θ : Y →+ Y) (J R : Set ι)
    (δ : Multiplicative X →* ℂˣ) (H : X →+ ℝ) : ℂ :=
  if dualSplitRank P θ J = dualSplitRank P θ R + 1 then
    -∑ᶠ (i : ι) (_ : i ∈ R) (_ : i ∉ J),
      ((|H (P.root i)| : ℝ) : ℂ) * rootCasimirFactor P δ i
  else 0

/-- MW's `SC^{G_R}_M(δ)` (IX.2.2 (3), p. 1005): if `d = a_M - a_{G_R} = 1`,
`-∑_{α ∈ R ∖ J} k_{Ĝ_R}(α̂)⁻¹ |α|_{A_M}| (1 - α(δ))⁻¹ (1 - α(δ)⁻¹)⁻¹`, and `0` otherwise. -/
def stableCasimirFunction (P : RootDatum ι X Y) (θ : Y →+ Y) (J R : Set ι)
    (δ : Multiplicative X →* ℂˣ) (H : X →+ ℝ) : ℂ :=
  if dualSplitRank P θ J = dualSplitRank P θ R + 1 then
    -∑ᶠ (i : ι) (_ : i ∈ R) (_ : i ∉ J),
      ((stableRootIndex P θ J R i : ℂ))⁻¹ * ((|H (P.root i)| : ℝ) : ℂ) *
        rootCasimirFactor P δ i
  else 0

/-- The group `Z(M̂)^Γ / Z(Ĝ_R)^Γ` over which the endoscopic sums run. -/
abbrev dualCentreQuotient (P : RootDatum ι X Y) (θ : Y →+ Y) (J R : Set ι) : Type u :=
  dualFixedCentre P θ J ⧸ (dualFixedCentre P θ R).subgroupOf (dualFixedCentre P θ J)

end Definitions

/-- Mœglin–Waldspurger IX.2.2 (4), printed p. 1006: for a root datum `(X, Y)` of finite rank
with a finite set of roots, an action `θ` of complex conjugation on `Y`, the roots `J` of a Levi
subgroup `M` and every set `R ⊇ J` of roots,
`C^{G_R}_M(δ) = ∑_{s ∈ Z(M̂)^Γ / Z(Ĝ_R)^Γ} i_M(G_R, G'(s)) SC^{G'(s)}_M(δ)`, where `G'(s)` has
roots `R(s)`, for every `δ ∈ T(ℂ)` and every `H ∈ 𝔞_T`. Each class `q` is represented by
`Quotient.out q`; the summand depends only on `q`. -/
def CasimirDecompositionStatement : Prop :=
  ∀ (ι X Y : Type u) [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
    [Module.Finite ℤ Y] (P : RootDatum ι X Y) (θ : Y →+ Y) (J : Set ι),
    IsLeviRootSet P θ J →
    ∀ R : Set ι, J ⊆ R → ∀ (δ : Multiplicative X →* ℂˣ) (H : X →+ ℝ),
      innerCasimirFunction P θ J R δ H =
        ∑ᶠ q : dualCentreQuotient P θ J R,
          (endoscopicIndex P θ R (Quotient.out q : dualFixedCentre P θ J) : ℂ) *
            stableCasimirFunction P θ J
              (endoscopicRootSet P R (Quotient.out q : dualFixedCentre P θ J)) δ H

/-- Mœglin–Waldspurger IX.2.2, Proposition, printed p. 1005, at the level of the functions that the
operators multiply by: let `𝓡` be a family of root sets containing `J`, stable under
`R ↦ R(s)` for `s ∈ Z(M̂)^Γ` (the groups reached by the recursion IX.2.1 (1) from `G`), and let
`Sδ(R)` satisfy the recursion IX.2.1 (1) for `z = Ω`, with `δ^{G_R}_M(δ, Ω) = C^{G_R}_M(δ)`
(IX.1.7):
`Sδ(R) = C^{G_R}_M(δ) - ∑_{s ∈ Z(M̂)^Γ / Z(Ĝ_R)^Γ, s ≠ 1} i_M(G_R, G'(s)) Sδ(R(s))`.
Then `Sδ(R) = SC^{G_R}_M(δ)` for every `R ∈ 𝓡`. -/
def StableCasimirStatement : Prop :=
  ∀ (ι X Y : Type u) [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
    [Module.Finite ℤ Y] (P : RootDatum ι X Y) (θ : Y →+ Y) (J : Set ι),
    IsLeviRootSet P θ J →
    ∀ (δ : Multiplicative X →* ℂˣ) (H : X →+ ℝ) (𝓡 : Set (Set ι)) (Sδ : Set ι → ℂ),
      (∀ R ∈ 𝓡, J ⊆ R) →
      (∀ R ∈ 𝓡, ∀ s ∈ dualFixedCentre P θ J, endoscopicRootSet P R s ∈ 𝓡) →
      (∀ R ∈ 𝓡, Sδ R = innerCasimirFunction P θ J R δ H -
        ∑ᶠ (q : dualCentreQuotient P θ J R) (_ : q ≠ 1),
          (endoscopicIndex P θ R (Quotient.out q : dualFixedCentre P θ J) : ℂ) *
            Sδ (endoscopicRootSet P R (Quotient.out q : dualFixedCentre P θ J))) →
      ∀ R ∈ 𝓡, Sδ R = stableCasimirFunction P θ J R δ H

/-- The two statements of this module: the decomposition IX.2.2 (4) and the Proposition IX.2.2 at
the level of functions. -/
def StableCasimirPropositionStatement : Prop :=
  CasimirDecompositionStatement.{u} ∧ StableCasimirStatement.{u}

end Langlands.Stabilization.Local.Archimedean
