# The spherical Hecke character of an irreducible summand of `L²([GL_n])`

`Langlands.Automorphic.DiscreteHeckeIsolation.GeneralLinearL2SphericalHeckeCharacterStatement`
concerns a number field `F : Type`, a natural number `r`, a finite place `p` of `F` and a subspace `P`
of canonical `L²([GL_{r+1}])` (`RestrictionSplitCentre.canonicalMeasure`). The subspace `P` is
an irreducible subrepresentation of the right regular representation
`canonicalL2RightAction` of `GL_{r+1}(𝔸_F)`, in the sense of
`Langlands.Analysis.IsIrreducibleSubrepresentation`: it is closed, nonzero and invariant, and its
only closed invariant subspaces are `0` and `P`.

The statement uses the restriction `canonicalL2LocalAction F r p` of the right regular
representation to `GL_{r+1}(F_p)`. It assumes that some nonzero vector of `P` is fixed by
`GL_{r+1}(𝒪_p)` (`Correspondence.sphericalSubgroup`) under this restriction. It concludes that
there is a `ℂ`-algebra homomorphism `χ` from the spherical Hecke algebra
`Unramified.SphericalHeckeAlgebra` of `GL_{r+1}(F_p)` to `ℂ` with
`HasSphericalHeckeCharacterOn (canonicalL2LocalAction F r p) P χ`. That is, `P` has a nonzero
`GL_{r+1}(𝒪_p)`-fixed smooth vector, and every element `h` of the algebra acts on every
`GL_{r+1}(𝒪_p)`-fixed smooth vector of `P` as multiplication by `χ h`. The action is the
Library's corner action `smoothSphericalHeckeAction` on the smooth part, for the Haar measure
that gives `GL_{r+1}(𝒪_p)` mass one. A vector fixed by the open subgroup `GL_{r+1}(𝒪_p)` is
smooth, so the hypothesis and the first clause of the conclusion say the same thing.

## Mathematical argument

The statement is derived from two standard facts. The first is the commutativity of the
spherical Hecke algebra (Getz–Hahn, Theorem 5.5.2). The second is Schur's lemma for unitary
representations (Folland, Theorem 3.5(a)).

Write `K = GL_{r+1}(𝒪_p)`, `G_p = GL_{r+1}(F_p)` and `G^p` for the group of adelic points with
trivial component at `p`. Let `V` be the space of `K`-fixed vectors of `P`.

1. The right regular representation is unitary, because right translations preserve the
   invariant measure. So `V` is a closed subspace, and it is nonzero by hypothesis.
2. An element of the spherical Hecke algebra is a finite combination of characteristic
   functions of double cosets `K g K = ⊔ g_i K`. Its corner action on a `K`-fixed vector `x` is
   the finite sum `∑ σ(g_i) x`. It therefore maps `V` into `V`, because `P` is invariant. The
   group `G^p` commutes with `G_p` and preserves `V`. The adjoint of the operator of `K g K` is
   the operator of `K g⁻¹ K`. So the operators of the Hecke algebra and of `G^p` on `V` form a
   self-adjoint set `Λ` of bounded operators.
3. `V` is irreducible under `Λ`. Let `W ⊆ V` be a nonzero closed `Λ`-invariant subspace, and let
   `e` be the orthogonal projection onto the `K`-fixed vectors. For `g = g_p g^p` and `w ∈ W`,
   `e σ(g) w = (e σ(g_p) e)(σ(g^p) w)`, and `e σ(g_p) e` is a Hecke operator. Hence `e` maps the
   closed invariant subspace spanned by `W` into `W`. By the irreducibility of `P` that subspace
   is `P`, so `V = e P ⊆ W`.
4. The Hecke algebra is commutative and commutes with `G^p`, so each Hecke operator commutes
   with `Λ`. The proof of Schur's lemma in Folland, Theorem 3.5(a), applies to the self-adjoint
   set `Λ`: an operator commuting with `Λ` that is not scalar would give a nontrivial spectral
   projection commuting with `Λ`, whose range would contradict step 3. So each `h` acts on `V`
   as a scalar `χ h`, and `χ` is an algebra homomorphism because the corner action is.

At the chosen finite place `p`, the hypothesis is that `P` contains a nonzero
`GL_{r+1}(𝒪_p)`-fixed vector. The statement applies to one finite place at a time, over any
number field: it does not assume the compactness of the adele quotient, and it makes no
assertion about almost all places.

## Sources

- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, Springer, 2024.
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`, Theorem 5.5.2, p. 147
  (PDF p. 162): the unramified Hecke algebra is commutative. Proposition 7.1.2 and the
  preceding paragraph, p. 184 (PDF p. 197), describe the Hecke character of an unramified
  representation.
- G. B. Folland, *A Course in Abstract Harmonic Analysis*, second edition, CRC Press, 2015.
  `folland-2015-abstract-harmonic-analysis-second`, SHA-256
  `c82467bfa77428c32d3e1a5d1cbdc11129511e0c61da2f9d8fbc717776b9e542`, Proposition 3.4,
  pp. 76–77 (PDF pp. 89–90), and Theorem 3.5 (Schur's lemma), p. 77 (PDF p. 90).
