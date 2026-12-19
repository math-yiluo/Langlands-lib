# Reflections and characters of centralizers of wall cocharacters

This file proves the reflection input for the direction half of the
positivity of negative Iwasawa heights (Arthur, *The characters of discrete
series as orbital integrals*, Invent. Math. 32 (1976), Lemma 3.6;
Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343
(2009), §4.3). The argument pairs heights with characters of the centralizer
\(Z(\nu_0)\) of a cocharacter \(\nu_0\) of the split torus \(A_0\). The
restriction to \(A_0\) of such a character is invariant under the part of
the relative Weyl group that fixes \(\nu_0\). Therefore its vector is
orthogonal to every root of the realized subspace that vanishes at
\(\nu_0\).

The setting is a `RootRealization i R` (from
`Langlands.Endoscopy.Weighted.CentralizerRealization`): a split torus
\(A_0\to G\), a real inner product space \(E\) containing the finite set
\(R\), and a linear isomorphism from \(\mathbb R\otimes X_*(A_0)\) onto a
subspace of \(E\) (the *realized subspace*). The image of the cocharacter
\(\nu\) under this isomorphism is `Rr.vector ν`.

## Statements

- `RootRealization.vector_injective`: distinct cocharacters have distinct
  vectors. The cocharacter lattice of a split torus is torsion free, hence
  flat over \(\mathbb Z\), so \(X_*(A_0)\to\mathbb R\otimes X_*(A_0)\) is
  injective.
- `RootRealization.mem_centralizer_of_isNormalizingPoint`: let \(n\) be a
  rational point of \(G\) that normalizes \(A_0\) through an automorphism
  \(\sigma\) of \(A_0\) (`IsNormalizingPoint i n σ`). If \(\sigma\) fixes
  the cocharacter \(\nu_0\), then \(n\) lies in the dynamic centralizer
  \(Z(\nu_0)\) of \(\nu_0\) composed with \(A_0\to G\). The proof
  identifies the dynamic centralizer with the torus centralizer of
  \(\mathbb G_m\) and checks the commutation on points.
- `RootRealization.innerIso_hom_comp_rationalCharacter`: a rational
  character of a group scheme over \(F\) is invariant under every inner
  automorphism by a rational point. The proof is the computation
  \(\psi(n x n^{-1}) = \psi(n)\psi(x)\psi(n)^{-1} = \psi(x)\) in the
  commutative group of points of \(\mathbb G_m\).
- `RootRealization.eq_zero_of_forall_inner_vector`: a vector \(x\) of the
  realized subspace with \(\langle \mathrm{vector}(\nu), x\rangle = 0\) for
  every cocharacter \(\nu\) is zero. The realized subspace is the image of
  \(\mathbb R\otimes X_*(A_0)\), and every element of that tensor product
  is a sum of multiples of pure tensors \(1\otimes\nu\). Hence \(x\) is
  orthogonal to itself.
- `RootRealization.inner_eq_zero_of_centralizerCharacter`: assume that
  `Rr.RealizesReflections` holds. Let \(\alpha\in R\) lie in the realized
  subspace with \(\langle \mathrm{vector}(\nu_0), \alpha\rangle = 0\). Let
  `iZ : Z ⟶ G` represent the dynamic centralizer of \(\nu_0\), let
  `s : A₀ ⟶ Z` satisfy `s ≫ iZ = i`, and let \(\psi\) be a rational
  character of \(Z\). If a vector \(d\in E\) satisfies
  \(\langle d, \mathrm{vector}(\nu)\rangle = \langle \psi\circ s, \nu\rangle\)
  for every cocharacter \(\nu\) of \(A_0\), then
  \(\langle d, \alpha\rangle = 0\).

## Proof of the last statement

`RealizesReflections` gives a rational point \(n\) of the normalizer of
\(A_0\). Its automorphism \(\sigma\) (`normalizingAut i n`) acts on vectors
of cocharacters as the orthogonal reflection in \(\alpha\). Since
\(\langle \mathrm{vector}(\nu_0), \alpha\rangle = 0\), the reflection fixes
\(\mathrm{vector}(\nu_0)\). By injectivity, \(\nu_0\circ\sigma = \nu_0\), so
\(n\in Z(\nu_0)(F)\). Since `iZ` represents \(Z(\nu_0)\), \(n\) is the image
of a rational point \(z\) of \(Z\). Because `iZ` is a monomorphism, the
relation \(i\circ\mathrm{Int}(n) = \sigma\circ i\) lifts to
\(\sigma\circ s = s\circ \mathrm{Int}(z)\). Hence \(\psi\circ s\circ\sigma =
\psi\circ s\), and the lattice pairing satisfies
\(\langle\psi\circ s, \nu\circ\sigma\rangle = \langle \psi\circ s,
\nu\rangle\). Substituting the reflection formula gives
\[
  \frac{2\langle \mathrm{vector}(\nu), \alpha\rangle}{\langle\alpha,\alpha\rangle}
  \,\langle d, \alpha\rangle = 0
\]
for every \(\nu\). If \(\langle d,\alpha\rangle\ne 0\), then
\(\alpha\ne 0\) and \(\alpha\) is orthogonal to every
\(\mathrm{vector}(\nu)\), so \(\alpha = 0\) by the previous statement, a
contradiction.
