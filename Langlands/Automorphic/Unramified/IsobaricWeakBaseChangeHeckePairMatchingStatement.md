# Euler matching of pairs with a Hecke character under isobaric weak base change (statement)

Module `Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeHeckePairMatchingStatement`,
namespace `Langlands.Global.CuspidalPairFunctionalEquation`. It contains one proposition
definition and no proof:
`IsobaricWeakBaseChangeHeckePairMatchingStatement.{uF, uE, uP, uQ, uI, uV, uW}`.

In words: let `E/F` be a cyclic extension of number fields of degree `ℓ`, `κ` a Hecke character
of `F` whose kernel is `F^× N(𝔸_E^×)`, and `μ` a Hecke character of `F`. Let `π` be a cuspidal
automorphic representation of `GL_{r+1}(𝔸_F)` and `Π = Π_1 ⊞ ⋯ ⊞ Π_k` isobaric data over `E`
that is a weak base change of `π`. Then at almost all finite places `v` of `F`

`∏_{j=0}^{ℓ−1} L_v(s, (π ⊗ κ^j) × μ) = ∏_{w | v} ∏_i L_w(s, Π_i × (μ ∘ N_{E/F}))`,

and the same for the contragredient pairs. In the Library's terms: the family of the `ℓ`
pair setups `(π, μ)` over `F`, the `j`-th twisted by `κ^j`, and the family of the pair setups
`(Π_i, μ ∘ N_{E/F})` over `E` satisfy `CofiniteSphericalPairRankFamilyMatching`.

## Setting and notation from the Library

- `AutomorphicTwistSetup.{uF, uP} ψ r t` (module
  `Langlands.Automorphic.AssociatedGammaAutomorphicFamily`): a pair of cuspidal realizations
  `T` of `GL_{r+1}` and `T'` of `GL_{t+1}` with contragredients `Td`, `Td'`, spectral
  presentations in the universe `uP` with irreducible admissible local components, local
  additive characters and measures, and archimedean parameters. Here `t = 0`: the second
  realization has rank one.
- `RankOneHecke.cuspidal χ` (module `Langlands.Automorphic.RankOneHeckeRealization`) is the
  cuspidal realization of `GL_1` given by a Hecke character `χ`. The hypotheses ask that the
  second realization of each setup lie in the isomorphism class of `RankOneHecke.cuspidal μ`
  over `F`, respectively of `RankOneHecke.cuspidal (μ.comp ideleClassNorm)` over `E`.
- `κ.HasNormKernel E` (module `Langlands.Global.Arithmetic.HeckeCharacterNormKernel`): `κ`
  vanishes exactly on the image of the idele-class norm from `E` (Arthur–Clozel, Chapter 3,
  §4, printed p. 202). For cyclic `E/F` such a character exists (`cyclicNormKernelCharacter`)
  and has order `[E : F]`.
- `IsobaricData.IsWeakBaseChangeOf.{uF, uE, uV, uW} DE DF` (module
  `Langlands.Automorphic.Unramified.IsobaricWeakTransfer`): the ranks agree and the Satake
  parameters of attached spectral systems (presentations in the universes `uV` over `F` and
  `uW` over `E`) satisfy the weak base change relation at almost all places: at a place `w`
  of `E` above an unramified `v`, the parameters at `w` are the `f_w`-th powers of those at
  `v`, `f_w` the residue degree.
- `CofiniteSphericalPairRankFamilyMatching` (module
  `Langlands.Automorphic.Unramified.PairFamilyArchimedeanGammaOrderStatement`): at almost all
  finite places `v` of `F` all setups are spherical at `v` and above `v`, the places above `v`
  are unramified, and the product of the twisted local L-factors (and of the dual L-factors)
  over the family over `F` equals the product over the places `w | v` and over the family over
  `E`.

## Statement

`IsobaricWeakBaseChangeHeckePairMatchingStatement`: for all number fields `F`, `E` with
`[Algebra F E]`, `E/F` Galois with cyclic Galois group, compact adele quotients, a finite type
`I`, additive characters `ψ`, `ψE`, ranks `r` and `m : I → ℕ`, Hecke characters `κ`, `μ` of `F`
with `κ.HasNormKernel E`, a setup `A : AutomorphicTwistSetup ψ r 0` over `F` and setups
`U i : AutomorphicTwistSetup ψE (m i) 0` over `E`, if

- `A.T'` is isomorphic to `RankOneHecke.cuspidal μ`,
- each `(U i).T'` is isomorphic to `RankOneHecke.cuspidal (μ ∘ N_{E/F})`,
- the isobaric data `∑_i [(U i).T]` is a weak base change of the singleton `[A.T]`,

then `CofiniteSphericalPairRankFamilyMatching (fun _ : Fin [E : F] => A) (fun j => κ ^ j) U`.

Remarks on the form.

- The constituents of the isobaric data over `E` are listed by the setups `U i`; a constituent
  of multiplicity `n` is listed `n` times.
- The cyclicity of `E/F` is needed. For a Galois extension with group `S_3` and `κ` the
  quadratic character of its quadratic subextension (whose norm group is the norm group of
  `E`), the trivial characters `π = 1` and `Π = 1` and a place `v` with Frobenius of order 3
  give `(1 − βX)^{−6}` on the left and `(1 − β^3 X^3)^{−2}` on the right, `β = μ_v(ϖ_v)`.

## Why the statement is true

Let `ℓ = [E : F]`. Take `v` outside the finite set of places where `E/F` is ramified, where
`μ` is ramified, where a setup fails to be spherical at `v` or above `v` (these sets are
finite: the exceptional sets of the presentations are finite), and where the weak base change
relation fails. Let `f` be the residue degree of the places above `v` and `g = ℓ / f` their
number. Write `α_1, …, α_{r+1}` for the Satake parameters of `π_v`, `β = μ_v(ϖ_v)`, `q` the
order of the residue field, `X = q^{−s}`.

1. *The twisted factors over `F`.* The local component `κ_v` is unramified, trivial on the
   local norms and of exact order `f`: by class field theory its kernel is
   `N(E_w^×)`, of index `f` (as in Arthur–Clozel, Chapter 3, proof of Theorem 3.1, printed
   p. 201, where the value of the character at a uniformizer is a root of unity of order
   `f_v`). So `κ_v(ϖ_v) = ζ` is a primitive `f`-th root of unity and

   `∏_{j<ℓ} L_v(s, (π ⊗ κ^j) × μ)^{−1} = ∏_i ∏_{j<ℓ} (1 − α_i β ζ^j X) = ∏_i (1 − (α_i β)^f X^f)^g`,

   since `j ↦ ζ^j` runs `g` times through the `f`-th roots of unity.
2. *The factors over `E`.* At each place `w | v`, `(μ ∘ N)_w` is unramified with value
   `μ_v(N ϖ_w) = β^f` at a uniformizer, the residue field has `q^f` elements, and by the weak
   base change relation the Satake parameters of `⊞_i Π_{i,w}` are the `α_i^f`. So the product
   over `i` is `∏_i (1 − α_i^f β^f X^f)^{−1}`, and the product over the `g` places `w | v`
   equals the left side.
3. *Contragredients.* The contragredient pairs have the inverse Satake parameters and the
   twist `κ^{−j}` (the dual factor of the setup twisted by `χ` is that of `Td` twisted by
   `χ^{−1}`, `AutomorphicTwistSetup.finiteData_specs`); the same computation applies, `ζ^{−j}`
   also running `g` times through the `f`-th roots of unity.
4. In the Library, `localFactors` at a finite spherical place is given by the twisted
   presentations' local classes, and the rank-one realizations have the local components of
   their Hecke characters; the identities above are then identities of the `lFactor` and
   `dualLFactor` of `localFactors` and of `numberFieldProductFactors`.

## Provenance

Derived content, formulated for this Library. The computation is that of Arthur–Clozel,
*Simple algebras, base change, and the advanced theory of the trace formula*, 1989, Chapter 3,
proof of Theorem 3.1 (printed p. 201), where `∏_i L^S(s, π ⊗ π'^∨ ⊗ η^i)` is compared with
`∏_i L^S(s, π ⊗ π^∨ ⊗ η^i)` by the same identity `∏_{j}(1 − a ζ^j X) = (1 − a^f X^f)^{ℓ/f}`;
here it is applied to a pair with a Hecke character and its base change, with the definition
of weak base change of Chapter 3, Definition 1.1 (printed p. 199).

## Use

A premise of
`Langlands.Automorphic.Unramified.RestrictedCyclicBaseChangeComplexPlaceCompatibilityReductionStatement`,
where it feeds `Langlands.Global.CuspidalPairFunctionalEquation.PairFamilyArchimedeanGammaOrderStatement`
with the twists of a cuspidal representation and of its isobaric weak base change by Hecke
characters of large weight.
