# Existence of Kottwitz's local test datum and spherical base change

Module `Langlands.Shimura.Unitary.KottwitzSphericalBaseChangeExistenceProof`.

## Main result

`Langlands.Shimura.KottwitzLocal.sphericalBaseChangeExistence σ n hΦ` proves
`SphericalBaseChangeExistenceStatement.{u, v, w, uU} σ n hΦ` (module
`KottwitzSphericalExistenceStatements`) at all four universe parameters. Its binders are exactly
those of the statement. The statement's body uses neither the scalar tower `E → K → A` nor
`Module.Finite ℚ A`, so the elaborated proposition does not take these instances, and the
theorem does not assume them either.

The statement says: let `0 < n`. At a prime `p` unramified in `K`, for every unramified chart
`c`, every `θ : ℂ → ℚ̄_p`, every signature function `nfun` with `nfun i + nfun ī = n` and
every `j > 0`, there are a test datum `D : TestDatum c θ nfun j` and a spherical base change
`SphericalBaseChange hΦ D`. This is the existence of the functions `φ_j` and `f_j` of
Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §5, printed p. 662, and Kottwitz, *Shimura varieties and twisted
orbital integrals*, Math. Ann. 269 (1984), §2.

## Proof

The theorem is one application of `sphericalBaseChangeExistence_of_inputs` (module
`KottwitzSphericalBaseChangeReduction`). That reduction derives the statement from five
propositions, and each one is proved in its own module:

| hypothesis | proposition | proof | module |
| --- | --- | --- | --- |
| `hC` | `GeometricChartExistenceStatement σ n` | `geometricChartExistence σ n` | `KottwitzGeometricChartProof` |
| `hX` | `FrobeniusExtensionExistenceStatement.{uU}` | `frobeniusExtensionExistence` | `KottwitzFrobeniusExtensionExistence` |
| `hT` | `ChartLevelTopologyStatement σ n` | `chartLevelTopology σ n` | `KottwitzChartLevelTopologyProof` |
| `hI` | `IwasawaExponentsExistenceStatement σ n hΦ` | `iwasawaExponentsExistence σ n hΦ` | `KottwitzIwasawaProof` |
| `hS` | `SatakeIsomorphismStatement σ n hΦ` | `satakeIsomorphism σ n hΦ` | `KottwitzSatakeIsomorphismProof` |

The first three propositions are stated in `KottwitzTestDatumInputStatements` and the last two
in `KottwitzSatakeInputStatements`. The declarations are in the namespace
`Langlands.Shimura.KottwitzLocal` and the modules under `Langlands.Shimura.Unitary`.

`KottwitzSphericalBaseChangeReduction.md` describes the reduction. It obtains
`Module.Finite ℚ A` from the geometric chart. It then combines the geometric chart, the
Frobenius extension of degree `localDegree p θ nfun * j`, the openness and compactness of the
two levels, and the Hodge representative `diag(p, …, p, 1, …, 1)` with multiplier `p` into the
test datum. It then constructs the base-change homomorphism between
the two spherical Hecke algebras by transporting the norm of cocharacters through the two
Satake isomorphisms.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
