# Cuspidal embeddings inside covered standard Levis of GL_r

Module `Langlands.Covering.KazhdanPatterson.CoverCuspidalEmbedding`,
namespace `Langlands.KazhdanPatterson`.

Throughout, `F` is a nonarchimedean local field, `σ` a central two-cocycle
of \(\mathrm{GL}_r(F)\) with values in the `n`-th roots of unity, `D` an
open local splitting whose topology `D.topology` is put on the cover
\(\widetilde G\) = `σ.Extension`, and `hn : (n : F) ≠ 0`. For sets
`I ⊆ K` of simple roots, \(\widetilde M_I\) = `kpStandardLevi σ I` is the
covered standard Levi subgroup, \(r^K_I\) = `kpLeviJacquet σ D hn hIK` the
normalized Jacquet functor from \(\widetilde M_K\) to \(\widetilde M_I\),
\(i^K_I\) = `kpLeviInduction σ D hn hIK` normalized parabolic induction,
and `IsKPStandardCuspidal σ D hn I ρ` says that \(r^I_J\rho = 0\) for every
proper subset `J ⊂ I`. These are defined in
`Langlands.Covering.KazhdanPatterson.CoverStandardFamily`. The two input
statements `KPLeviParabolicGeometryStatement` and
`KPLeviParabolicStagesStatement` are those of
`Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryStatements`.

The module proves the embedding assertion of Bernstein–Zelevinsky
Theorem 2.5 inside every covered standard Levi subgroup. It uses the
parabolic geometry and transitivity of Jacquet restriction.

## Sources

- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
  reductive p-adic groups. I*, Ann. Sci. ENS (4) 10 (1977), 441–472
  (literature ID `bernstein-zelevinsky-1977-induced-i`, SHA-256
  `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`).
  Theorem 2.5, printed p. 447 (PDF p. 8), states the embedding and
  refers to earlier proofs. The argument here uses the minimal Jacquet
  module of §2.14(1), printed p. 449 (PDF p. 10), and the adjunction
  and transitivity of Proposition 2.3(b)–(c), printed p. 446 (PDF p. 7).
- E. Kaplan and D. Szpruch, *A note on the representation theory of
  central extensions of reductive p-adic groups*, Comm. Algebra 51 (2023),
  4363–4371 (literature ID `kaplan-szpruch-2023-central-extensions`, SHA-256
  `a1d8dd15ccce446b61ddd6f14766dbb194ade104968a776d621f64eeaf55d0cb`).
  Section 3, printed p. 4368 (PDF p. 7), gives the parabolic functor
  properties for finite central extensions.

## Jacquet functors between covered standard Levis

- `kpLeviJacquet_map_surjective` proves that \(r^K_J\) carries surjective
  intertwiners to surjective ones by applying
  `CuspidalEmbedding.jacquet_map_surjective` to the semidirect
  decomposition `kpStandard_isSemidirectDecomposition_of_subset` of
  \(\widetilde P_J\cap\widetilde M_K\).
- `nontrivial_kpLeviJacquet_self` proves \(r^K_K\tau\neq 0\) for \(\tau\neq 0\).
  The radical \(\widetilde U_K\) meets \(\widetilde M_K\) trivially, so
  the Jacquet relations vanish and the class of a nonzero vector is
  nonzero.
- `subsingleton_of_iso` transfers vanishing along an isomorphism of
  smooth representations.
- `exists_cuspidal_kpLeviJacquet` uses transitivity of Jacquet restriction
  to find a nonzero cuspidal Jacquet module \(r^K_I\tau\), `I ⊆ K`, for
  any nonzero \(\tau\) of \(\widetilde M_K\). The proof takes `I` of
  least cardinality among the subsets of `K` with \(r^K_I\tau\neq 0\)
  (`K` itself is one, by `nontrivial_kpLeviJacquet_self`). For
  `J ⊂ I`, transitivity identifies \(r^I_J r^K_I\tau\) with
  \(r^K_J\tau\), which vanishes by minimality.
- `IsKPStandardCuspidal.of_surjective` uses surjectivity of the Jacquet
  maps to show that quotients of cuspidal representations are cuspidal.

## Embedding assertion of Theorem 2.5

`kpLeviCuspidalEmbedding_of_geometry_stages` proves the first clause of
`KPLeviCuspidalTheoryStatement`. For every `K`, every irreducible smooth
representation `τ` of \(\widetilde M_K\) is a subrepresentation of
\(i^K_I\rho\) for some `I ⊆ K` and some irreducible representation `ρ` of
\(\widetilde M_I\) with `IsKPStandardCuspidal σ D hn I ρ`.

`exists_kpLeviCuspidalQuotient_and_embedding` provides both the quotient
and the embedding. First `exists_cuspidal_kpLeviJacquet` gives `I ⊆ K`
with \(r^K_I\tau\) nonzero and cuspidal. The geometry
statement gives compactness of
\((\widetilde P_I\cap\widetilde M_K)\backslash\widetilde M_K\) and that
\(\widetilde U_I\cap\widetilde M_K\) is a limit of compact subgroups,
hence unimodularity of the modulus
(`isUnimodularModulus_of_isLimitOfCompactSubgroups`).
`CuspidalEmbedding.exists_irreducible_quotient_embedding` then produces an
irreducible quotient `ρ` of the Jacquet module (finite generation comes
from the compact quotient) and the embedding of `τ` into its induction via
first adjointness. The quotient `ρ` is cuspidal by
`IsKPStandardCuspidal.of_surjective`. The embedding clause uses the
resulting embedding. The finite-length and association arguments use the
surjective Jacquet intertwiner.
