# An irreducibility criterion for genuine representations of covers of GL_r

This file states the irreducibility criterion of Kaplan, Lapid and Zou,
Lemma 5.4 and Corollary 5.5. It states them and does not prove them.

## Lemma 5.4 for the composition (r)

`KPIrreducibilityCriterionStatement` is Lemma 5.4 in the case
\(\beta=(r)\), where the larger group is the whole cover. Let \(F\) be a
nonarchimedean local field and take a normalized central cocycle for
\(\mathrm{GL}_r(F)\) with coefficients in \(\mu_n(F)\), with \(n\) nonzero in
\(F\). The supplied local splitting gives the cover its topology. Fix a
faithful coefficient character \(\epsilon\); all representations are
genuine for it. For a block shape \(B\), the refinement \(\gamma\) of the
lemma, let \(\tau\) be an irreducible genuine smooth representation of the
covered standard Levi, and let \(\pi\) be a nonzero genuine smooth
representation of the cover of finite length. The zero representation
satisfies both conditions below, so the source's tacit assumption
\(\pi\neq0\) is stated explicitly.

Write \(i_B\) for normalized induction along the standard block parabolic
(`kpNormalizedInduction`), \(\bar i_B\) for normalized induction along the
opposite parabolic (`kpOppositeNormalizedInduction`), and \(r_B\) for the
normalized Jacquet functor (`kpNormalizedJacquet`). Assume:

1. \(\pi\) is a subrepresentation of \(i_B(\tau)\) and a quotient of
   \(\bar i_B(\tau)\), each given by an actual injective or surjective
   intertwiner;
2. \(\tau\) occurs with multiplicity one in the Jordan–Hölder series of
   \(r_B(i_B(\tau))\), expressed by `HasJordanHolderMultiplicity`: some
   composition series has exactly one factor equivalent to \(\tau\).

Then \(\pi\) is irreducible.

The source states the lemma for any composition \(\beta\), with \(\pi\) a
representation of the covered Levi \(G_\beta\) and the parabolics taken
inside it. The file treats \(\beta=(r)\), which is the case used for
representations of the full cover and the case needed for
Corollary 5.5. The cocycle is any locally split normalized central
cocycle, so the Kazhdan–Patterson covers are an instance. The source
proves the lemma as in the linear case. Suppose \(\pi\) has an irreducible
subrepresentation \(\pi_0\neq\pi\), and let \(\pi_1\) be an irreducible
quotient of \(\pi/\pi_0\). Frobenius reciprocity applied to
\(\pi_0\subset i_B(\tau)\) makes \(\tau\) a quotient of \(r_B(\pi_0)\).
Second adjointness applied to the surjection
\(\bar i_B(\tau)\to\pi_1\) makes \(\tau\) a subrepresentation of
\(r_B(\pi_1)\). By exactness of \(r_B\), the Jordan–Hölder series of
\(r_B(\pi)\subset r_B(i_B(\tau))\) would then contain \(\tau\) twice.

## Corollary 5.5

`KPProductIrreducibilityCriterionStatement` is Corollary 5.5 for the
Kazhdan–Patterson covers \(G_s\) of \(\mathrm{GL}_s(F)\) with parameter
\(c\). The field contains a primitive \(n\)-th root of unity, \(H\) is the
arithmetic Hilbert symbol or its inverse, and each cover is the
determinant twist of the cocycle `steinbergKPCocycle` built from the
central type A Steinberg kernel, whose coefficient homomorphism sends the
torus defects to \(H^{-1}\). Each \(G_s\) has a supplied local splitting.
These are the hypotheses of the segment statements, such as
`KPSegmentSocleHeadStatement`.

Let \(B=(r_1,\dots,r_k)\) be a block shape of \(r\) with \(k\ge1\), and
let \(\sigma_i\) be irreducible genuine representations of
\(G_{r_i}\). Let \(\omega\) be a character of the centre of \(G_r\).
With supplied block-to-ambient comparisons, let \(\tau\) be a metaplectic
tensor product of \((\sigma_1,\dots,\sigma_k)\) for \(\omega\) on the
covered Levi of \(B\), and \(\tau'\) one of \((\sigma_k,\dots,\sigma_1)\)
for \(\omega\) on the covered Levi of the reversed shape
`BlockShape.reverse`. Then
\((\sigma_1\times\dots\times\sigma_k)_\omega=i_B(\tau)\) and
\((\sigma_k\times\dots\times\sigma_1)_\omega=i_{B^{\mathrm{rev}}}(\tau')\).
Let \(\pi\) be a nonzero genuine representation of \(G_r\) of finite
length.
Assume:

1. \(\pi\) is a subrepresentation of
   \((\sigma_1\times\dots\times\sigma_k)_\omega\) and a quotient of
   \((\sigma_k\times\dots\times\sigma_1)_\omega\);
2. \(\tau=(\sigma_1\otimes\dots\otimes\sigma_k)_\omega\) occurs with
   multiplicity one in the Jordan–Hölder series of
   \(r_B((\sigma_1\times\dots\times\sigma_k)_\omega)\).

Then \(\pi\) is irreducible. The corollary follows from the lemma
because the reversed product is the normalized induction of \(\tau\)
along the opposite parabolic, after conjugating by a lift of the matrix
reversing the blocks.

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group over
  a non-archimedean local field*, Represent. Theory 27 (2023),
  pp. 1041–1087. See §5.1 for the functors, with the opposite parabolic
  induction on p. 1068 (PDF p. 28), and §5.3, Lemma 5.4 and
  Corollary 5.5, p. 1070 (PDF p. 30).
  [DOI 10.1090/ert/659](https://doi.org/10.1090/ert/659)
- The source cites A. Mínguez and V. Sécherre, *Représentations lisses
  modulo ℓ de GL_m(D)*, Duke Math. J. 163 (2014), Lemme 2.5, for the
  linear case.
