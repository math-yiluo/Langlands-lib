# Cuspidal supports of discrete `GL_n` summands with matching finite constituents

`GeneralLinearDiscreteCuspidalSupportComparisonStatement F r` concerns two
closed irreducible subrepresentations `T` and `T'` of the right action on
canonical `L²([GL_{r+1}])` over a number field `F`. Each has a supplied
automorphic form realization, `Q` and `Q'`, with its map to `L²`. If `T` and
`T'` have isomorphic finite constituents at every finite place outside a
finite set, then any multiset `D` with `Q.HasCuspidalSupport D` equals any
multiset `D'` with `Q'.HasCuspidalSupport D'`. The multiset entries are
positive ranks paired with full cuspidal isomorphism classes. The field
and local carriers are in universe zero. The compactness instance for
`AdeleQuotient F` is used in the cuspidal spectral presentations.

## Proof

`IsClosedIrreducible.isIrreducibleSubrepresentation` converts the
irreducibility hypothesis on `T` into the one used by the Hilbert
factorization lemmas. Closedness gives completeness of the carrier.

In `finiteConstituent_equiv_of_summandRealization`, let `A` be an
irreducible admissible matrix representation that embeds in the finite
local representation of `Q` at `p`. Pull back `A` along
`GeneralLinearLocalChart.localChart` to the group-scheme points. Compose
its local embedding with the realization map to canonical `L²`. The
composition is injective, its range lies in `T`, and it intertwines the
action along `AdelicGroupPoints.ofPlace` by the local compatibility of the
realization. The chart preserves smoothness, admissibility and
irreducibility. `finite_factor_isotypic` now compares the occurrence
of `A` with the supplied finite constituent of `T`.

`cuspidalSupport_eq_of_matching_finiteConstituents` unpacks the two supports
into cuspidal spectral presentations and constituents `A p`, `A' p` of
their normalized block inductions. Enlarge the finite exceptional set by
the exceptional sets of both systems of block presentations and by the
set outside which `A p` is spherical. At each remaining place, both
systems have spherical inducing factors. The two applications of the
local comparison, composed with the hypothesized equivalence of finite
constituents, identify `A p` and `A' p`. Transporting across this equivalence
makes the spherical `A p` a common subquotient of the two induced
representations. `cuspidalInducingDataRigidity` matches the inducing
classes by a bijection. Mapping the finite index multisets along the
bijection proves `D = D'`.

## Sources

Flath's Hilbert tensor product factorization gives isotypy of the finite
local occurrences by taking a partial inner product with a vector in
the product of the other local factors. The Lean proof uses
`Langlands.TraceFormula.L2Factorization.finite_factor_isotypic` directly.
This implements a Hilbert-space analogue of the isotypy argument in
Flath's proof of Theorem 1. The comparison of inducing data applies
Jacquet–Shalika's association theorem for matching unramified components
through `cuspidalInducingDataRigidity`. This gives the cuspidal-support
step of Badulescu's proof of strong multiplicity one for the discrete
spectrum.

- D. Flath, *Decomposition of representations into tensor products*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), proof of Theorem 1, printed
  pp. 179–180 (PDF pp. 175–176), and Theorem 4, printed p. 182 (PDF
  p. 178). Registered as `flath-1979-tensor-products`.
- H. Jacquet and J. Shalika, *On Euler products and the classification of
  automorphic forms II*, Amer. J. Math. 103 (1981), Theorem (4.4),
  printed p. 809 (PDF p. 34). Registered as
  `jacquet-shalika-1981-euler-products-ii`.
- A. I. Badulescu, *Global Jacquet–Langlands correspondence, multiplicity
  one and classification of automorphic representations*, Invent. Math.
  172 (2008), proof of Proposition 4.1, printed p. 411. Registered as
  `badulescu-2008-global-jl`.
