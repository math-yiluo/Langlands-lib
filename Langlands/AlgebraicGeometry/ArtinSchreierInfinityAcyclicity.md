# Local acyclicity of the Artin–Schreier covering near infinity

The module `Langlands.AlgebraicGeometry.ArtinSchreierInfinityAcyclicity` proves local
acyclicity of the projection `W₁ ⟶ Y₀` relative to the isotypic components of the direct image
along the covering `κ : N ⟶ W₁` of
`Langlands.AlgebraicGeometry.ArtinSchreierInfinityFactorization`. All declarations are in the
namespace `Langlands.AlgebraicGeometry`.

Coefficients are a commutative ring `T` in universe `u + 1`; `forgetSheaf F` is the underlying
abelian sheaf of an étale sheaf `F` of `T`-modules. Local acyclicity is the weil-conjectures
notion `AlgebraicGeometry.Etale.IsLocallyAcyclicRelative` for abelian sheaves.

## Main results

| Declaration | Statement |
| --- | --- |
| `isLocallyAcyclicRelative_forgetSheaf_of_smooth` | a smooth `f : X ⟶ S` is locally acyclic relative to `forgetSheaf F` for a locally constant `F`, when `n = 0` in `T` for some `n > 0` that is a unit in `Γ(X, ⊤)` |
| `isUnit_ringChar_appTop` | for `T` finite with `#k` invertible, the characteristic of `T` is a unit on every scheme over `Spec k` |
| `infinityFactorCoverAction c z a` | the action of `a ∈ k` on `N`, the base change of `σ_a : u ↦ u / (1 + a u)` |
| `infinityFactorIsotypicIso c z ψ` | `ζ^*(image e_ψ(β)) ≅ image e_ψ(κ)` |
| `isLocallyAcyclicRelative_image_isotypicIdempotent_infinityFactor` | `W₁ ⟶ Y₀` is locally acyclic relative to `forgetSheaf (image e_ψ(κ))` |

Here `e_ψ(β)` and `e_ψ(κ)` are the isotypic idempotents `Etale.isotypicIdempotent` of `β_* T` and
`κ_* T` for the actions of `k`, with `T` finite and `#k` invertible in `T`.

The last theorem takes three hypotheses, the propositions
`LocallyAcyclicRetractStatement`, `LocallyAcyclicFiniteDirectImageStatement` and
`LocallyAcyclicUniversalHomeomorphismStatement` of
`Langlands.AlgebraicGeometry.EtaleLocalAcyclicityTransport`. This module does not prove them.

## Proofs, as implemented

**Smooth local acyclicity.** The proof follows the weil-conjectures proof of
`AlgebraicGeometry.Etale.isIso_strictLocalSpecialization_smooth_proper_prime`. The underlying
abelian sheaf of `F` is locally constant: the trivializing étale cover of `F` also trivializes
it, since `sheafCompose` with `forget₂` preserves constant sheaves. Each element `m` of a stalk
satisfies `n • m = 0`, through `sheafFiberCompIso`. Its order divides `n`. When the residue
characteristic `ℓ` is not zero, it is a prime with `ℓ ∤ n`, as the image of `n` in the residue
field is a unit. The weil-conjectures theorems
`AlgebraicGeometry.Etale.isLocallyAcyclicRelative_of_locallyConstant_torsion` and
`AlgebraicGeometry.Etale.smooth_localAcyclicity` conclude.

`isUnit_ringChar_appTop`: `p = ringChar k` divides `#k`, which is invertible in `T`, so `p` is
invertible in `T`. By `isUnit_iff_not_dvd_char`, `p` does not divide the characteristic `n` of
`T`. So `n` is a unit in `k` and in every `k`-algebra.

**The isotypic components.** The action on `N` is the lift through the square
`isPullback_infinityFactorCover`. It fixes `κ` (`infinityFactorCoverAction_comp`) and is additive
(`infinityFactorCoverAction_add`). `infinityFactorIsotypicIso` is
`upperStarImageIsotypicIdempotentIso` of `Langlands.AlgebraicGeometry.EtaleIsotypicExtensionByZero`
for that square.

**Local acyclicity on `W₁`.** At a geometric point `x` of `W₁`:

1. `image e_ψ(κ)` is a retract of `κ_* T`, through `image.ι` and `factorThruImage` and the
   weil-conjectures lemma `image_ι_comp_factorThruImage_isotypicIdempotent`. The retract
   hypothesis reduces to `κ_* T`. Its underlying abelian sheaf is the direct image of the
   underlying abelian sheaf of `T` (`lowerStarCompForget₂Iso` is the identity).
2. The finite direct image hypothesis reduces to local acyclicity of `N ⟶ Y₀` relative to the
   underlying sheaf of `T` at every point `n` of `N` above `x`.
3. `N ⟶ Y₀` is `ρ` followed by the smooth `M ⟶ Y₀` (`infinityFactorCoverMap_over`). The pullback
   of the underlying sheaf of `T_M` along `ρ` is isomorphic to the underlying sheaf of `T_N`.
   This uses `upperStarForget₂Comparison` and the monoidal unit isomorphism `εIso` of `ρ^*`. The
   universal homeomorphism hypothesis, applied through this isomorphism and the retract
   hypothesis, reduces to `M ⟶ Y₀` at `n ≫ ρ`.
4. `M ⟶ Y₀` is smooth and `T_M` is locally constant (`isLocallyConstantSheaf_unit`), so
   `isLocallyAcyclicRelative_forgetSheaf_of_smooth` applies with `n = ringChar T`.

## Source

N. Katz and G. Laumon, *Transformation de Fourier et majoration de sommes exponentielles*, Publ.
Math. IHÉS 62 (1985), proof of Théorème (2.4.1): the Artin–Schreier sheaf is a direct factor of
the direct image along the finite covering (Lemme (2.4.2)), and near infinity the covering
factors through a radicial surjective morphism and a smooth morphism. Local acyclicity of smooth
morphisms enters through the weil-conjectures theorem
`AlgebraicGeometry.Etale.smooth_localAcyclicity`.
