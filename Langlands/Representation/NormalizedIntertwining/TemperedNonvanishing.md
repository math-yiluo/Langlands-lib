# Nonvanishing of the block intertwining integrals

This module, in the namespace `Langlands.NormalizedIntertwining.TemperedStrict`, proves that a
value of the standard block intertwining integral `M(σ, π, s)` is nonzero as soon as the blocks
are irreducible:

```text
theorem intertwiningIntegral_ne_zero {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))
    [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    (μF : Measure F.Carrier) [μF.IsAddHaarMeasure]
    (π : Blocks F.canonicalTopologicalData B)
    (hπ : ∀ i, Representation.IsIrreducible (π i).representation) (s : Fin B.length → ℂ)
    {A : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μF σ π s A) : A ≠ 0
```

Here `B` is a block shape of any `N` (including `N = 0`), `σ` a permutation of its blocks, `F` a `p`-adic field
with the structure of its canonical topological data, and `μF` any additive Haar measure.
`IsIntertwiningIntegral μF σ π s A` says that, for every `f ∈ I(π, s)`, the function
`g ↦ (A f)(w_σ g)` (read through the reindexing of the block tensor product) represents the
Library's weak standard integral of `f` over `(U ∩ U') \ U'`, where `U` is the radical of the
standard block parabolic `P` and `U' = w_σ⁻¹ U_{σB} w_σ` is the target radical. The hypothesis
`hA` concerns this one point `s`; no convergence beyond what `hA` asserts is used.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), IV.1(10), states that the rational family
`J_{P'|P}` is nonzero; its argument evaluates the integral at the identity on a section supported
near `P`. This module uses that supported-section argument at one fixed parameter `s` where the
integral converges, for the block parabolics of `GL_N(F)`, and proves that the value at `s` is
nonzero; it does not treat the rational family. The general
argument is the Library's `HasIntegral.eval_one_sourceTestVector_ne_zero`
(`Plancherel/StandardIntertwiningNonvanishing`): if `Q` is a compact open subgroup with the
local product property `HasSourceLocalProduct P U U' Q`, `v ≠ 0` is fixed by `P ∩ Q` under the
Levi-inflated inducing action and the quotient measure is compatible with Haar measures on `U'`
and `U ∩ U'`, then every representing function of the integral of the test vector supported on
`P Q` with value `v` at `1` is nonzero at `1`. This module supplies those inputs for the block
parabolics.

## The local product property

The results of this section are stated for `N = m + 1`, where the principal congruence
subgroups `K(a)` of the Library are defined.

- `inversionSection_mem_oppositeUnipotentSubgroup`: the representatives `w_σ⁻¹ n w_σ` of the
  inversion coordinates of `(U ∩ U') \ U'` lie in the opposite block radical `Ū`. On entries
  strictly above the block diagonal they vanish; on diagonal blocks they are the identity, since
  `n` has no entries in a pair of rows and columns that `σ` keeps in the same block.
- `hasSourceLocalProduct_principal`: for `a > 0` and the principal congruence subgroup
  `Q = K(a) = 1 + ϖ^a M_N(𝒪)` (`principalLevelOpenSubgroup F.Carrier m a`), every `x ∈ U'` with
  `x ∈ P Q` is `x = u q` with `u ∈ U` and `q ∈ Q ∩ U'`. Write `x = h · b` with `h ∈ U ∩ U'` and
  `b = w_σ⁻¹ n w_σ ∈ Ū` (the Library's `intersectionChart`), and `x = p₀ k` with `p₀ ∈ P`,
  `k ∈ Q`. The block Iwahori factorization of `K(a)` (`BlockShape.principalBlockFactorization`)
  writes `k⁻¹ = o · m' · w` with `o ∈ Q ∩ Ū`, `m'` in the Levi and `w ∈ U`. Then `x o ∈ P`,
  hence `b o ∈ P`; since `b o ∈ Ū` and `Ū ∩ P = 1`
  (`BlockShape.eq_one_of_mem_oppositeUnipotentSubgroup_of_mem_parabolic`), `b = o⁻¹ ∈ Q`. So
  `u = h`, `q = b` works.

## Test vectors

- `exists_pos_mem_fixedVectors_principal`: every vector `v` of a smooth representation of the
  block Levi is fixed by `P ∩ K(a)` for some `a > 0`, under the Levi-inflated inducing action
  (the Levi action through the projection `P → M`, twisted by the Haar half-modulus of `M` on
  `U`). Choose an open stabilizer `K_v` of `v` in `M`; the set of `q ∈ P` whose Levi projection
  lies in `K_v ∩ K(1)` is open and contains `1`, so it contains `P ∩ K(a)` for some `a > 0`
  (`exists_pos_principalLevelOpenSubgroup_subset`). On such `q` the projection fixes `v`, and the
  half-modulus is `1` because the projection lies in the compact open subgroup `K(1)`
  (`HaarModulus.closedHalfCharacter_eq_one_of_mem_compactOpen`).
- `exists_ne_zero_embeddedInducing`: for irreducible blocks the inducing representation
  `π[s]` on the embedded Levi has a nonzero vector. Its carrier is the tensor product
  `π_1 ⊗ ⋯ ⊗ π_m` of the block carriers. Each block is a simple module over the group algebra
  (Mathlib's `Representation.irreducible_iff_isSimpleModule_asModule`), hence nonzero, so each
  block has a basis with a nonempty index type; the tensor product basis
  (`Basis.piTensorProduct`) then has a basis vector, which is nonzero.

## The proof of `intertwiningIntegral_ne_zero`

The common step is `intertwiningIntegral_ne_zero_of_testVector`, for any `N`: if `v ≠ 0` in
`π[s]` is fixed by `P ∩ Q` (under the Levi-inflated inducing action) for a compact open subgroup
`Q` of `GL_N(F)` with the local product property, then `A ≠ 0`. Take Haar measures `μU'` on `U'`
and `μI` on `U ∩ U'` compatible with the inversion measure
(`exists_isCompatible_inversionMeasure`). The test vector `φ = sourceTestVector … Q … v` of the
Levi-twisted induction corresponds, through the identity-of-carriers equivalence
`Induction.smoothInducedEquiv (leviTwistedInducingEquiv …)`, to an `f ∈ I(π, s)` with
`toLeviTwisted f = φ`. By `hA f`, the function `g ↦ (A f)(w_σ g)` represents the integral of `φ`,
so `HasIntegral.eval_one_sourceTestVector_ne_zero` (with the closedness of the Levi and of `U'`)
gives `(A f)(w_σ) ≠ 0` after reindexing. If `A = 0`, this value would be the image of `0` under
the reindexing, which is `0`.

The theorem takes a nonzero `v` from `exists_ne_zero_embeddedInducing` and splits on `N`:

- `N = m + 1`: choose `a > 0` with `v` fixed by `P ∩ K(a)`
  (`exists_pos_mem_fixedVectors_principal`) and take `Q = K(a)`, which is compact and has the
  local product property (`hasSourceLocalProduct_principal`).
- `N = 0`: take `Q = ⊤`, the whole group `GL_0(F)`, which has one element. It is compact, the
  local product property holds with `u = 1` and `q = x`, and every element of `P ∩ Q` is `1`, so it
  fixes `v`.
