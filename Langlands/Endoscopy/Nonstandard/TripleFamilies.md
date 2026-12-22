# Matched measure families from identified centralizers

Module `Langlands.Endoscopy.Nonstandard.TripleFamilies` splits
`Langlands.Endoscopy.Nonstandard.TripleMatchedFamiliesStatement` into three
inputs and states the reduction. `TripleMatchedFamiliesStatement` says that
matched normalized measure families exist at corresponding regular points of a
nonstandard triple (module `Langlands.Endoscopy.Nonstandard.TripleSumTransfer`).
The measures are those of Waldspurger, *L'endoscopie tordue n'est pas si tordue,
intégrales orbitales* (manuscript, 2006), §3.10, p. 39:

- a Haar measure on the rational points of a connected reductive group
  corresponds to a Haar measure on its Lie algebra when the two agree, through
  the exponential, on all small open neighborhoods of `0`;
- the measures on the centralizers of stably conjugate points correspond under
  the canonical isomorphism that stable conjugacy determines between these
  centralizers.

The file states the three inputs and the reduction and proves none of them.

## Statements

### `IdentifiedCentralizersStatement`

The setting:

- `F` is a field of characteristic zero and `K` is an algebraic closure of `F`;
- `T : LeviTriple A B`, and `X` is a toral point with `ToralRegular X`;
- `Y` and `Z` are rational Lie algebra points of `A` and `B`;
- `g` and `h` are geometric points of the groups with `AtTorus A g Y X` and
  `AtTorus B h Z (T.lieMap X)`. That is, `Ad(g)` moves `Y` to the toral vector of
  `X`, and `Ad(h)` moves `Z` to that of `T.lieMap X`.

The statement gives an `F`-linear isomorphism
`e : centralizerLie A Y ≃ₗ[F] centralizerLie B Z` with two properties:

1. for every rational centralizer direction `V` of `Y`, some toral point `U`
   satisfies `AtTorus A g V U`, that is, `Ad(g)` moves `V` into the pinned torus;
2. for every such `V` and every toral point `U`, `AtTorus A g V U` holds exactly
   when `AtTorus B h (e V) (T.lieMap U)` holds.

So `e` is `Ad(h)⁻¹ ∘ T.lieMap ∘ Ad(g)` restricted to the rational centralizer,
read through the toral vectors. It is the identification of centralizers that
`LeviTriple.IdentifiesCentralizers` requires, with the same conjugators `g` and
`h`, and property 2 is two-sided.

Mathematical origin. `X` is regular, so `Ad(g)` carries the centralizer of `Y`
onto the Lie algebra of the pinned torus of `A`, and `Ad(h)` carries that of
`Z` onto the torus of `B`. On these tori `T.lieMap` is a `K`-linear
isomorphism. The composite is defined over `F`: for a Galois automorphism `σ`,
the elements `σ(g) g⁻¹` and `σ(h) h⁻¹` normalize the tori. They act there
through Weyl elements, which regularity determines uniquely, and `T.lieMap`
intertwines the Galois and Weyl actions of the two tori. This is the
transport of centralizers used in §1.7 and §3.10 of the manuscript.

### `OrbitMeasuresExistStatement`

The setting: `F` is a nonarchimedean local field of characteristic zero, `dg` is
an ambient Haar measure (`AmbientHaar A`), `X` is regular, and
`Y ∈ stableToralClass A.pin X`. The statement asserts:

1. orbit measures exist at `Y`: `Nonempty (OrbitMeasures dg Y)`;
2. for every additive Haar measure `dV` on `centralizerLie A Y` there are orbit
   measures `m : OrbitMeasures dg Y` with `m.dV = dV`.

`OrbitMeasures dg Y` consists of the centralizer Lie measure, a right-invariant
Haar measure `dt` on the stabilizer of `Y` related to it through the
exponential (`ExponentialMeasures`), and a quotient measure compatible with
`dg` and `dt`. Part 2 is the correspondence of §3.10 between Lie algebra and
group Haar measures, together with the existence of the compatible quotient
measure. The stabilizer of a regular semisimple point is the group of rational
points of a torus, so it is unimodular, and so is the reductive ambient group.

### `TripleFamiliesReductionStatement`

The statement is the implication

`LieKernel.ToralRepsStatement → OrbitMeasuresExistStatement →
IdentifiedCentralizersStatement → TripleMatchedFamiliesStatement`.

`Langlands.Endoscopy.LieKernel.ToralRepsStatement` gives finite transversals of
the rational orbits in a regular stable toral class.

Mathematical origin of the reduction. Fix transversals `Yᵢ` and `Zⱼ` and
conjugators to the tori, and let `eᵢⱼ` be the identifications of centralizers.
Fix one Haar measure on the centralizer at one reference point. Transporting
it along the identifications gives centralizer Lie measures at all points.
These measures are matched in pairs because property 2 makes the composite
identifications again admissible.
