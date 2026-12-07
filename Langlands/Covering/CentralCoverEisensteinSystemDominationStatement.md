# Domination of the Eisenstein system on a finite central covering

The proof of Bernstein–Lapid, Proposition 8.4, derives a system `Ξ_main` from the
equations of the characterizing system `Ξ_fnl`. `CoverEisensteinSystemDominationStatement`
formulates that domination for a finite central covering with the same hypotheses as
`CoverEisensteinMeromorphicContinuationStatement`. It is the covering counterpart of
`Langlands.Global.EisensteinSystemDominationStatement`.

The input is a cover automorphic function `φ` on
`j_U(U(𝔸)) σ(M(F)) \ E`, for the given parabolic and rational Levi, together with the
root, matrix-height and smoothness data. There is a regularity threshold `R₀` fixed before
choosing a coordinate isomorphism `e : ℂⁿ ≃ X^*(P) ⊗ ℂ` and a bounded open set
`W ⊆ ℂⁿ`. For each such choice the statement gives:

- A maximal split torus and generic cocharacter, with the corresponding maximal-parabolic
  unipotent radicals and elements in the split torus. `LocalFinitenessCoverData` supplies
  the lifts of the unipotent radicals and the positive real torus.
- Admissible `CoverLocalFinitenessData` for `Ξ_main` over the whole coordinate space `ℂⁿ`.
- A compact finite-level subgroup `L` of the covering and a growth threshold `R₁`.

For every `R ≥ R₁`, the statement then gives an analytic system on `W` of scalar
continuous linear equations `eqn i s v = c i s` on `UniformGrowthFrechetSpace … R L`.
At every `s ∈ W` its solution set is contained in the solution set of `Ξ_main(s)` at
the same `R` and `L`. Each solution has an underlying cover automorphic function on
`σ(G(F)) \ E`. When `e s` is `R₀`-regular, there is exactly one solution, and its
underlying function is `eisensteinSeries hK π σ φ (e s)`.

The homogeneous equations (8.2a) of the source come from the convolution eigenvalue
relations. Equation (8.2b) tests combinations of constant terms against rapidly decreasing
functions, with the contribution from `φ` giving the inhomogeneous term. The proof of
Proposition 8.4 deduces (8.3), uses Lemma 8.1 to show automorphy, identifies the solution on
the regular region, and derives the equations of §7.2. The covering proposition packages
these consequences through the operators in `CentralCoverLocalFinitenessStatement` and
the scalar equations on one uniform-growth space. Local finiteness of `Ξ_fnl` follows
from the separate local-finiteness input by
`coverEisensteinAnalyticSystem_of_localFiniteness_of_domination`.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), 187–234. Literature ID
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`, SHA-256
  `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.
  See Lemma 8.1, pp. 221–222, §8.4, pp. 223–224, especially (8.2a), (8.2b), (8.3)
  and the last paragraph of the proof of the proposition, and the Corollary of §8.6,
  p. 226, for the use of bounded open sets and a common growth exponent.
- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series* (1995),
  I.1.3 and I.1.4, pp. 3–4. Literature ID `moeglin-waldspurger-1995-hypotheses-notation`,
  SHA-256 `f629f59c8774b80b155f60ef935ceccd4c5c5c1e87a1ea793baec0875749e770`.
