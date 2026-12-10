# Conjugacy representatives on a split group

The module `Langlands.Shimura.Unitary.SplitConjugacyRepresentatives` (namespace
`Langlands.Shimura.KottwitzLocal`) treats a group `X` identified with a product
`(Π i, H i) × J` of finitely many factors `H i` (`i : Fin m`) and a complementary factor `J`,
with a twist `Θ` of `X` acting componentwise through twists `θ i` of the `H i` and `θJ` of `J`.
From representatives of the twisted conjugacy classes in each factor it builds representatives
on `X`, and it proves that a sum of twisted orbital integrals over these representatives, with
product signs, is the product of the local signed orbital sums times a unit factor for `J`.

## Setting

- `D : (Π i, H i) × J ≃* X` is a group isomorphism (in the section on orbital integrals, an
  isomorphism of topological groups `≃ₜ*`). `θ i : H i →* H i`, `θJ : J →* J` and
  `Θ : X →* X` are twists with `hΘ : Θ (D p) = D (piTwist θ p.1, θJ p.2)` for all `p`.
- `ConjugacyRepresentatives θ Y` (module `KottwitzStableOrbitalMatching`) is a finite family
  `rep : Fin count → Y` of points of a set `Y` that meets every `θ`-twisted conjugacy class
  of a point of `Y` (`covers`) and whose members are pairwise not twisted conjugate
  (`distinct`). Twisted conjugacy is `IsTwistedConjugate ⊤`.
- `finPiFinEquiv : (Π i : Fin m, Fin (n i)) ≃ Fin (Π i, n i)` is Mathlib's enumeration of
  tuples of indices.
- In the section on orbital integrals, each `H i` and `J` is a Hausdorff, locally compact,
  second countable topological group with its Borel σ-algebra, `X` is a topological group
  with its Borel σ-algebra, and `θ i`, `θJ` are continuous. Quotients `LeftQuotient C` carry
  the Borel σ-algebra.

## Definitions

- `splitStableSet D Y yJ` is the set of points `D (z, yJ)` of `X` with `z i ∈ Y i` for all `i`.
- `splitConjugacyRepresentatives D θ θJ Θ hΘ r yJ`, for representatives
  `r i : ConjugacyRepresentatives (θ i) (Y i)`, is the family of representatives of the
  `Θ`-twisted classes in `splitStableSet D Y yJ` with `count = Π i, (r i).count` and
  `rep k = D (fun i => (r i).rep (finPiFinEquiv.symm k i), yJ)`
  (`splitConjugacyRepresentatives_rep`, by `rfl`).

## Results

- `isTwistedConjugate_split_iff`: `D p` and `D p'` are `Θ`-twisted conjugate if and only if
  `p.1 i` and `p'.1 i` are `θ i`-twisted conjugate for every `i` and `p.2`, `p'.2` are
  `θJ`-twisted conjugate.
- `sum_splitConjugacyRepresentatives`: for `g i : Fin (r i).count → ℂ`,
  `Σ_k Π_i g i (finPiFinEquiv.symm k i) = Π_i Σ_j g i j`, the sum running over the indices of
  `splitConjugacyRepresentatives D θ θJ Θ hΘ r yJ`.
- `splitTwistedOrbital_product_of_symm_eq`: the Library theorem `splitTwistedOrbital_product`
  (module `TraceFormula/PiTwistedOrbitalProduct`) restated for a point `δ` of `X` and a pair
  `p` with `D.symm δ = p`, with the local data indexed by `p.1 i` and `p.2` instead of
  `(D.symm δ).1 i` and `(D.symm δ).2`. Its conclusion keeps the existence of the centralizer
  measure `M` (finite on compacts, positive on open sets, right invariant) and of the
  quotient measure `ν'` compatible with `Measure.map D ((Measure.pi μ).prod μJ)` and `M`, and
  the product formula for the twisted orbital integral at `δ` of
  `x ↦ (Π i, f i ((D.symm x).1 i)) · 1_U((D.symm x).2)`; it omits the formula for the mass of
  boxes.
- `sum_splitTwistedOrbital_eq_prod`: let `r i : ConjugacyRepresentatives (θ i) (Y i)`, let
  `μ i` be σ-finite measures on `H i`, finite on compacts, and let
  `o i : RegularOrbitalMeasures (θ i) (μ i) (Y i)` (module `BaseChange/RegularOrbitalProfiles`)
  supply, at each point of `Y i`, a right-invariant Haar measure on the twisted centralizer and
  a compatible quotient measure. Let `μJ` be a regular Haar measure on `J`, `U` a compact open
  subgroup of `J` with `θJ U ⊆ U`, `yJ ∈ U`, `mJ` a regular right-invariant Haar measure on the
  `θJ`-twisted centralizer of `yJ`, `νJ` compatible with `μJ` and `mJ`, and suppose the twisted
  coset condition `IsTwistedCosetCondition θJ yJ U`. Then there are quotient measures `ν' k` at
  the representatives `rep k` of `splitConjugacyRepresentatives D.toMulEquiv θ θJ Θ hΘ r yJ`,
  each compatible with `Measure.map D ((Measure.pi μ).prod μJ)` and some centralizer measure
  that is finite on compacts, positive on open sets and right invariant, such that for all
  signs `sign i : Fin (r i).count → ℂ` and all `f i : H i → ℂ`

  `Σ_k (Π_i sign i (finPiFinEquiv.symm k i)) · TO_Θ(rep k, ν' k, x ↦ (Π i, f i ((D.symm x).1 i)) · 1_U((D.symm x).2))`
  `= (Π_i (r i).signedOrbitalIntegral (o i) (sign i) (f i)) · (μJ(U) / mJ(C_J ∩ U))`,

  where `signedOrbitalIntegral` is the signed sum `Σ_j sign i j · TO_{θ i}(rep j, f i)` of
  module `KottwitzStableOrbitalMatching`, `C_J` is the twisted centralizer of `yJ` and the
  last factor is the real number `(μJ U / mJ (Subtype.val ⁻¹' U)).toReal`. The quotient
  measures `ν' k` do not depend on the signs or on the functions.

## Proofs

`isTwistedConjugate_split_iff` transports a conjugator through `D` and compares components,
using `hΘ` and the injectivity of `D`. In `splitConjugacyRepresentatives`, a point
`D (z, yJ)` is covered by the representative whose index is the tuple of the local indices
covering the `z i` (combined by `finPiFinEquiv`); the complementary components agree, and
distinctness follows from the componentwise criterion and the distinctness of the local
families. `sum_splitConjugacyRepresentatives` is `Fintype.prod_sum` followed by reindexing
along `finPiFinEquiv.symm`.

`splitTwistedOrbital_product_of_symm_eq` substitutes `p := D.symm δ` and applies
`splitTwistedOrbital_product`. For `sum_splitTwistedOrbital_eq_prod`, at each index `k` the
lemma is applied with `δ = rep k`, `p = (fun i => (r i).rep (finPiFinEquiv.symm k i), yJ)`,
`hp = D.symm_apply_apply p` and the centralizer and quotient measures of `o i` at the local
representatives; the resulting measures are chosen for all `k` at once. Each summand then
equals `Π_i (sign i _ · TO_{θ i}(…)) · (μJ(U) / mJ(C_J ∩ U))`, and
`sum_splitConjugacyRepresentatives` turns the sum of the products into the product of the
local signed sums.

## Scope

- The representatives on `X` are built only for points whose complementary component is the
  fixed point `yJ`, and the test functions on `X` are products of factor functions with the
  unit indicator of `U` on `J`.
- The signs on `X` are products of local signs; the module does not relate them to Kottwitz
  signs of the centralizers in `X`.
- The quotient measures at the representatives on `X` are given by existence; the module does
  not show that the centralizer measures are Haar measures.

## Origin

Clozel (1991, §4.3, (4.10)–(4.11), printed p. 124) factors a weighted sum of twisted orbital
integrals over the adelic twisted conjugacy classes with a given stable norm as a leading
pairing times a product over places of local weighted sums of twisted orbital integrals. The
sums over representatives indexed by tuples of local representatives, and the identity
"sum of products equals product of sums", are the combinatorial and measure-theoretic core of
this factorization over a finite set of places, the remaining places contributing the unit
factor of the complementary group `J`. The obstruction pairing of Clozel's formula is not part
of this module; general signs `sign i` take the place of the local pairing weights. The
orbital product itself is the Library theorem `splitTwistedOrbital_product`.
