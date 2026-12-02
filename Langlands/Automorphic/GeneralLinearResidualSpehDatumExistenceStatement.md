# Existence of a finite-place cuspidal datum of Speh type

The module `Langlands.Automorphic.GeneralLinearResidualSpehDatumExistenceStatement` states
two propositions in the namespace `Langlands.Automorphic.DiscreteHeckeIsolation`.

## `GeneralLinearResidualSpehDatumExistenceStatement`

Let `F : Type` be a number field with compact additive adele quotient. Let `P` be an
irreducible closed invariant subspace of canonical `L²([GL_{r+1}])` and suppose
`¬ P ≤ canonicalFullAEL2CuspidalSubmodule …`. Fix a realization `(Q, j)` of `P` with
`IsCanonicalL2SummandRealization P Q j`.

The proposition supplies a finite-place cuspidal datum of `Q`, consisting of `k` blocks of
sizes `n i + 1` with sum `r + 1` and actual cuspidal realizations `T i`. Their spectral
presentations `T₀ i` have universe `.{0, 0}` and irreducible admissible finite local
components. The predicate `IsFiniteInducedConstituent hn T₀ h Q` records the local
subquotients of normalized induction, their embeddings in the local restrictions of `Q`,
and sphericity outside a finite set.

The datum comes with `m > 1` and a cuspidal realization `S` of `GL_{d+1}` trivial on the
positive split centre. The multiset of the classes `⟨n i, (T i).isoClass⟩` agrees with the
multiset of the `m` classes `⟨d, (S.heckeDeterminantTwist (spehBlockCharacter F m i)).isoClass⟩`
indexed by `Fin m`. The determinant exponents run from `(m - 1) / 2` to `(1 - m) / 2`
in steps of `-1`.

### Source correspondence

In Mœglin–Waldspurger, Théorème (ii), the discrete representations are the `J(V)` for
equal cuspidal blocks with the Speh shifts. Section II.3 identifies the local components by
the images of the normalized operators of §I.11, with the operators preserving the
spherical vector at almost every place. The description at the end of §II.3 picks out the
discrete contributions by requiring that the parameter space consist of a single point.
Getz–Hahn, Theorem 10.8.1, gives the formulation on the quotient by the positive split
centre. In that formulation, `m = 1` gives the cuspidal summands.

For the automorphic model of a residual summand, take the normalized cuspidal `σ` of
Getz–Hahn as `S`. The finite local components of the model are read through tensor
factorization. Taking `T i` to be the indicated determinant twists gives a witness of the
right total rank with the prescribed multiset. The local quotient description supplies
the weaker subquotient condition used by `IsFiniteInducedConstituent`.

## `GeneralLinearResidualSpehDatumExistenceReductionStatement`

This proposition says that `GeneralLinearResidualSpehDatumExistenceStatement` implies
`GeneralLinearResidualSpehDatumStatement`. Jacquet–Shalika's uniqueness of cuspidal
inducing data, in the form of Getz–Hahn, Corollary 10.7.3, pairs the blocks of the supplied
Speh datum with those of any datum of `Q` by a bijection of their index sets. Mapping the
multisets of all indices to the corresponding cuspidal classes gives the same multiset,
including multiplicities.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm.
  Sup. 22 (1989), 605–674. `moeglin-waldspurger-1989-residual-spectrum`, SHA-256
  `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`. Théorème (ii),
  p. 606 (PDF p. 3), §I.11, p. 640 (PDF p. 37), and §II.3, pp. 647–649
  (PDF pp. 44–46).
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, Springer,
  2024. `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
  Theorem 6.6.2, pp. 170–171 (PDF pp. 184–185), Corollary 10.7.3, p. 287 (PDF p. 299),
  and Theorem 10.8.1 and (10.36), pp. 289–290 (PDF pp. 301–302).
- D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure
  Math. 33, Part 1 (1979), 179–183. `flath-1979-tensor-products`, SHA-256
  `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`. Theorem 4, p. 182
  (PDF p. 178).
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  forms II*, Amer. J. Math. 103 (1981). `jacquet-shalika-1981-euler-ii`, SHA-256
  `4d3f68841a558631a1624482d497665c2b52059bb9e0b7333948b8d1610b57d8`.
  Theorem (4.4), p. 809 (PDF p. 34).
