import Langlands.Covering.GlobalMetaplecticTensorProduct

/-!
# Statements on Takeda's global metaplectic tensor product

Let `p : E →* GL_r(𝔸_K)` be a homomorphism from a topological group, `B` an ordered block shape
`r = r₁ + ⋯ + r_k`, `M̃ = coveredLevi p B`, `s` a lift of the rational points and `n` a natural
number, with Takeda's subgroups `H_i = GL_{r_i}(K) GL̃^{(n)}_{r_i}(𝔸)` and `H = M(K) M̃^{(n)}(𝔸)`
of `Langlands.Covering.GenuineBlockCovers`. This module states, for such general data under
explicit hypotheses, the properties of the construction of
`Langlands.Covering.GlobalMetaplecticTensorProduct` that Takeda establishes for the
Kazhdan–Patterson covers:

* `HasPowerBlockCommutation p B n`: for distinct blocks, `GL̃^{(n)}_{r_i}(𝔸)` commutes with
  `GL̃_{r_j}(𝔸)` in `M̃`;
* `CoveredBlockProductStatement`: under this commutation the ordered product `∏_i H_i → H` is
  multiplicative, and it is surjective when `r` is positive and `p` is surjective (Takeda's
  surjection (3.10));
* `BlockRestrictionTensorDescentStatement`: when the kernel of `p` is a central copy of the
  coefficients and the block spaces are genuine, every function in `V_{σ₁} ⊗ ⋯ ⊗ V_{σ_k}`
  factors through the ordered product (Takeda 2016, Proposition 5.2);
* `MetaplecticTensorRestrictionRationalInvariantStatement`: the functions in `σ` are left
  invariant under the lifted rational Levi;
* `MetaplecticInducedFunctionsAutomorphicStatement`: `Π`, realized by the scalar functions
  `metaplecticInducedFunctions`, consists of smooth genuine automorphic forms on `M̃` (Takeda's
  inclusion (3.13));
* `MetaplecticInducedFunctionsCuspidalStatement`: when the constant terms of the block spaces
  along the standard maximal block parabolic subgroups vanish, so do those of the functions in
  `Π` along the standard maximal block parabolic subgroups of every block (the computation in
  Takeda's Proposition 3.14, cuspidal part);
* `GlobalMetaplecticTensorProductStatement`: the conjunction of the five statements.

The statements are not proved here.
-/

universe u v w

open Langlands.Global
open Langlands.GeneralLinear (BlockShape)

namespace Langlands.Covering.GenuineAutomorphic

/-- Takeda's block commutation for the exponent `n`: for distinct blocks `i ≠ j`, every element of
`GL̃^{(n)}_{r_i}(𝔸)` commutes in `M̃` with every element of `GL̃_{r_j}(𝔸)`. -/
def HasPowerBlockCommutation {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v}
    [Group E] [TopologicalSpace E] (p : E →* AdelicGL K r) (B : BlockShape r) (n : ℕ) : Prop :=
  ∀ i j : Fin B.length, i ≠ j → ∀ x ∈ coveredBlockPowerSubgroup p B n i,
    ∀ y : coveredBlock p B j,
      Commute ((x : coveredBlock p B i) : coveredLevi p B) (y : coveredLevi p B)

/-- Takeda's surjection (3.10). If `GL̃^{(n)}_{r_i}(𝔸)` commutes with `GL̃_{r_j}(𝔸)` for all
distinct blocks, the ordered product `(h_i)_i ↦ h₁ ⋯ h_k` from `∏_i H_i` to `H` is multiplicative;
if moreover `r` is positive and `p` is surjective, it is surjective. -/
def CoveredBlockProductStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (r : ℕ) (E : Type v) [Group E] [TopologicalSpace E]
    (p : E →* AdelicGL K r) (B : BlockShape r) (n : ℕ) (s : RationalGL K r →* E)
    (hs : p.comp s = AdelicGL.rational K r),
    HasPowerBlockCommutation p B n →
      (∀ h h' : ∀ i, coveredBlockRationalPowerSubgroup p B n s hs i,
        coveredBlockProduct p B n s hs (h * h') =
          coveredBlockProduct p B n s hs h * coveredBlockProduct p B n s hs h') ∧
      (0 < r → Function.Surjective p → Function.Surjective (coveredBlockProduct p B n s hs))

/-- Takeda 2016, Proposition 5.2: descent of tensor products of genuine functions. Suppose that
the kernel of `p` is the image of an injective coefficient embedding `ι : A →* E` with central
image, and that every function in each `V i` is genuine for the restricted embedding
`coveredBlockCoefficient p B ι hι i` and a character `ε`. Then every function in
`V_{σ₁} ⊗ ⋯ ⊗ V_{σ_k}` (`blockRestrictionTensor`) on `∏_i H_i` is the pullback of a function on
`H` along the ordered product. -/
def BlockRestrictionTensorDescentStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (r : ℕ) (E : Type v) [Group E] [TopologicalSpace E]
    (p : E →* AdelicGL K r) (B : BlockShape r) (n : ℕ) (s : RationalGL K r →* E)
    (hs : p.comp s = AdelicGL.rational K r) (A : Type w) [Group A] (ι : A →* E)
    (hι : ∀ a, p (ι a) = 1) (ε : A →* ℂˣ)
    (V : ∀ i : Fin B.length, Submodule ℂ (coveredBlock p B i → ℂ)),
    Function.Injective ι → (∀ x, p x = 1 → ∃ a, ι a = x) → (∀ a x, ι a * x = x * ι a) →
    (∀ i, ∀ φ ∈ V i, IsGenuine (coveredBlockCoefficient p B ι hι i) ε φ) →
    ∀ F ∈ blockRestrictionTensor p B n s hs V,
      ∃ G : coveredLeviRationalPowerSubgroup p B n s hs → ℂ,
        F = G ∘ coveredBlockProduct p B n s hs

/-- The functions in `σ = σ₁ ⊗̃ ⋯ ⊗̃ σ_k` are automorphic on `H` in Takeda's sense: left invariant
under the lifted rational Levi `M(K)`. The hypotheses are that `r` is positive, `p` is surjective,
`GL̃^{(n)}_{r_i}(𝔸)` commutes with `GL̃_{r_j}(𝔸)` for distinct blocks, and every function in each
`V i` is left invariant under the restricted lift of `GL_{r_i}(K)`. -/
def MetaplecticTensorRestrictionRationalInvariantStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (r : ℕ) (E : Type v) [Group E] [TopologicalSpace E]
    (p : E →* AdelicGL K r) (B : BlockShape r) (n : ℕ) (s : RationalGL K r →* E)
    (hs : p.comp s = AdelicGL.rational K r)
    (V : ∀ i : Fin B.length, Submodule ℂ (coveredBlock p B i → ℂ)),
    0 < r → Function.Surjective p → HasPowerBlockCommutation p B n →
    (∀ i, ∀ φ ∈ V i, IsRationalInvariant (coveredBlockRationalLift p B s hs i) φ) →
    ∀ G ∈ metaplecticTensorRestriction p B n s hs V, ∀ γ ∈ B.leviSubgroup K,
      ∀ x : coveredLeviRationalPowerSubgroup p B n s hs, ((x : coveredLevi p B) : E) = s γ →
        ∀ h, G (x * h) = G h

/-- Takeda's inclusion (3.13), `Π ⊆ A(M̃)`. Suppose that `E` is a topological group, `p` is a
surjective local homeomorphism, `n` and `r` are positive, `GL̃^{(n)}_{r_i}(𝔸)` commutes with
`GL̃_{r_j}(𝔸)` for distinct blocks, and each `V i` consists of smooth genuine automorphic forms on
`GL̃_{r_i}(𝔸)` for the restricted coefficient embedding of `ι : A →* E`, a character `ε` and the
restricted rational lift. Then every function in `Π = metaplecticInducedFunctions p B n s hs V`
is a smooth genuine automorphic form on `M̃` for `ι`, `ε` and `s`. -/
def MetaplecticInducedFunctionsAutomorphicStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (r : ℕ) (E : Type v) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (p : E →* AdelicGL K r) (B : BlockShape r) (n : ℕ)
    (s : RationalGL K r →* E) (hs : p.comp s = AdelicGL.rational K r) (A : Type w) [Group A]
    (ι : A →* E) (hι : ∀ a, p (ι a) = 1) (ε : A →* ℂˣ)
    (V : ∀ i : Fin B.length, Submodule ℂ (coveredBlock p B i → ℂ)) (hr : 0 < r)
    (hp : IsLocalHomeomorph p),
    0 < n → Function.Surjective p → HasPowerBlockCommutation p B n →
    (∀ i, V i ≤ smoothGenuineAutomorphicForms (coveredBlockProjection p B i)
      (coveredBlockCoefficient p B ι hι i) ε (coveredBlockRationalLift p B s hs i) (B.positive i)
      (coveredBlockProjection_isOpenMap hp.isOpenMap i)) →
    metaplecticInducedFunctions p B n s hs V ≤
      smoothGenuineLeviAutomorphicForms p B (coveredLeviCoefficient p B ι hι) ε s hr hp.isOpenMap

/-- The computation in Takeda's Proposition 3.14, cuspidal part. Suppose that every function in
each `V i` is a continuous function on `GL̃_{r_i}(𝔸)`, left invariant under the restricted lift of
`GL_{r_i}(K)`, whose constant terms along the lift family `U i` vanish along the standard maximal
block parabolic subgroups of `GL_{r_i}`, indexed by the two-block shapes `r_i = a + b` with `a`
and `b` positive. Then for every function `Φ` in `Π = metaplecticInducedFunctions p B n s hs V`,
every block `i` and every `m`, the function `x ↦ Φ(x m)` on `GL̃_{r_i}(𝔸)` has the same property
(`leviCuspidalFunctions`). For Takeda's covers the passage from these maximal block parabolic
subgroups to all proper parabolic subgroups of `M` is the cuspidality comparison on the page of
`Langlands.Covering.GlobalMetaplecticTensorProduct`; it is not formalized. -/
def MetaplecticInducedFunctionsCuspidalStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (r : ℕ) (E : Type v)
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* AdelicGL K r)
    (B : BlockShape r) (n : ℕ) (s : RationalGL K r →* E) (hs : p.comp s = AdelicGL.rational K r)
    (U : ∀ i : Fin B.length,
      UnipotentLiftFamily (coveredBlockProjection p B i) (coveredBlockRationalLift p B s hs i))
    (V : ∀ i : Fin B.length, Submodule ℂ (coveredBlock p B i → ℂ)),
    (∀ i, V i ≤ cuspidalFunctionsImage (U i)) →
      metaplecticInducedFunctions p B n s hs V ≤ leviCuspidalFunctions p B s hs U

/-- The five statements of this module together: Takeda's surjection (3.10), the descent of tensor
products of genuine functions (Takeda 2016, Proposition 5.2), the rational invariance of `σ`, the
inclusion (3.13) of `Π` in the smooth genuine automorphic forms on `M̃`, and the cuspidal part of
Takeda's Proposition 3.14. -/
def GlobalMetaplecticTensorProductStatement : Prop :=
  CoveredBlockProductStatement.{u, v} ∧ BlockRestrictionTensorDescentStatement.{u, v, w} ∧
    MetaplecticTensorRestrictionRationalInvariantStatement.{u, v} ∧
    MetaplecticInducedFunctionsAutomorphicStatement.{u, v, w} ∧
    MetaplecticInducedFunctionsCuspidalStatement.{u, v}

end Langlands.Covering.GenuineAutomorphic
