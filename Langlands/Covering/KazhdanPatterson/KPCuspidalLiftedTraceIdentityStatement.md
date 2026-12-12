# The lifted trace identity over a metic cuspidal representation

`Langlands.KazhdanPatterson.KPCuspidalLiftedTraceIdentityStatement` is a
finite-place formulation of the spectral input to the proof of Mezo,
*Comparisons of general linear groups and their metaplectic coverings II*
(2001), Theorem 13.1 (iii), p. 575. The module states this input without
proving it.

## Statement

The global data through the hypotheses on `S` are those of
`KPCuspidalGlobalCorrespondenceStatement`. In particular `S` is a cuspidal
realization for `GL_r` with trivial action of the split centre, spherical at
infinity and metic at every finite place. The number field contains the
`n`-th roots of unity and the cover satisfies `KPMezoAssumptionOne`.

There is a finite set `V₀` of finite places such that the following holds for
every finite `V` containing `V₀`. For `v` in `V`, take a local component `τ v`
of `S` and a genuine local lift `τt v` in the sense of `IsKPCharacterLift`.
The splitting data `D v` must give the topology transported from the local
factor of the adelic cover. Fix any local Haar measures `μ v` and the
admissibility proofs for the lifts.

There is a family `X i` of genuine discrete subrepresentations of the
specified quotient `L²`, each lifting to `S` outside `V` at the finite
places. Each has irreducible admissible local components `π i v` at `v` in
`V`, expressed by `IsKPL2RightTranslationIsotypic`. The closed span of the
family contains every genuine discrete subrepresentation lifting outside
`V`. For every tuple of locally constant compactly supported test functions
on the local covers one has

\[
 \sum_i \prod_{v\in V}\Theta_{\pi_{i,v},\mu_v}(f_v)
 = \prod_{v\in V}\Theta_{\widetilde\tau_v,\mu_v}(f_v).
\]

`HasSum` requires convergence over finite subsets of the index type. The
family is independent of the test functions. Each index counts once. The
statement imposes neither pairwise inequivalence nor orthogonality. Both
sides use the same local measures, so changing one measure scales both
sides by the same factor.

## Relation to the comparison formula

The model is the display obtained from (47) in the proof of (iii). Mezo
uses (ii) to remove proper Levi terms and local matching to express the
linear side by characters of lifts. The index family and closed span express
the spectral sum with multiplicities in a concrete `L²` realization. This
is a derived input. Passing from the comparison to this form entails the
following mathematical steps.

* Mezo isolates unramified data outside an exceptional set by spherical
  Hecke traces. Here the outside condition is local character lifting.
  Identifying these conditions uses unramified correspondence, including
  sphericity on the cover for the lifts of the unramified components
  outside a sufficiently large set. See also Flicker and Kazhdan,
  *Metaplectic correspondence* (1986), §§16–19 and 27.3.
* The source includes infinite places. The finite-place form requires
  separating the infinite-place characters in the spectral comparison and
  accounting for all representations with the prescribed outside data.
  Simply dropping factors from an equality of products would not justify
  this step. The closed span clause requires exhaustion in the actual
  discrete spectrum, including multiplicity spaces.
* The formula uses every choice of local lift satisfying the stated
  conditions. The reason is the local correspondence with fixed central
  character and the minimal centre in this setting. Assumption 1 gives
  `gcd(n, r(1+2c)−1) = 1`, so the covered scalar centre lies over `n`-th
  powers. The character on these lifts is prescribed by the linear
  component and the kernel character. Local uniqueness and passage from
  matching functions to the stated test functions are part of the input.

No singleton assertion for the family or correspondence at the places of
`V` for its members is included in the conclusion.
