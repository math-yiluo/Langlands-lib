# Rows of a simple intertwiner on tame classes, general character

This file treats the transpose \(I^\sharp\) of a convergent simple intertwiner for the simple
transposition \(s_i\) and an arbitrary principal series character whose root power character at
the reversed simple root \((i+1,i)\) (`kpRootPowerCharacter … i.succ i.castSucc`) is trivial on the
integral units and has absolute value \(<1\) at \(\varpi^{-1}\). Equivalently, the root power
character at the positive simple root \((i,i+1)\) is trivial on the integral units and has absolute
value \(<1\) at \(\varpi\), as in the root condition of
`Langlands.Covering.KazhdanPatterson.KPWhittakerTameLowerBound`. This covers the intermediate steps
of a reduced decomposition of the longest permutation, where the character is no longer
exceptional. It proves the facts about these rows needed for the lower bound in Kazhdan and
Patterson's Theorem I.3.5 (*Metaplectic forms*, Section I.3, printed pp. 79–80): the Gauss-sum
coefficient of a row is nonzero, a row only reaches two classes, and a product of such steps along
a reduced word has a nonzero coefficient at the end of the path that applies every simple
transposition.

Notation: \(\varpi_0\) is the uniformizer as a unit, \(q\) is `LocalField.residueCardinality F`,
\(\gamma_t\) is `kpSimpleGaussTorus hn i hg t`, \(y=g^{-1}bg\), \(\delta_x\) is `P.torusDelta hn x`,
and classes are taken in \(\mathbb Z^{r+1}/\Lambda\) by `kpTameClass σ c`
(`Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleTameRange`).

## Preliminaries

- `measureReal_lattice_ne_zero`: every lattice \(\mathfrak p^k\) has nonzero volume for an additive
  Haar measure (it is open, nonempty and compact).
- `permutationInversionCount_mul_le`: the inversion count is subadditive, from
  `GeneralLinear.card_reversedPairs_mul_add`.

## Rows

- `exists_kpWhittakerTranspose_simple_torusEvaluation_eq`: under the hypotheses of
  `kpWhittakerTranspose_simple_torusEvaluation_eq_of_hilbert` with \(\pi=\varpi_0\), there are
  scalars \(A\ne0\) and \(B\) with
  \(I^\sharp(\mathrm{ev}_b)=A\,\mathrm{ev}_{y\gamma_{\varpi_0}}+B\,\mathrm{ev}_{y\gamma_{\varpi_0^{-j_0}}}\).
  Here \(A=\mu_F(\mathfrak p^2)\,g(\chi_\varpi^{-1},\psi_{\mathbb F_q})\,q\) is nonzero because the
  Gauss sum is nonzero (`gaussSum_residueAddChar_ne_zero`). The proof substitutes
  `kpSimpleShellFunction_uniformizer_zpow` into the formula of `KPWhittakerSimpleHilbertShell`.
- `kpWhittakerTranspose_simple_torusDelta_eq_zero_of_kpTameClass`: if the inducing subgroup is the
  tame one, \(I^\sharp(\mathrm{ev}_b)(\delta_x)=0\) unless the class of \(x\) is the class of \(b\) or
  its image under \(s_i\).
- `kpWhittakerTranspose_simple_torusDelta_ne_zero_of_kpTameClass`: if \(s_i\) moves the class of
  \(b\) and \(x\) lies in the class \(s_i[\text{class of }b]\), then
  \(I^\sharp(\mathrm{ev}_b)(\delta_x)\ne0\). Only the Gauss term contributes there.

## Supported functionals

`KPTameSupportedAt hn Q c ℓ m v`: a functional \(\ell\) on the inducing space of \(Q\) is supported at
the class \(m\) along the permutation \(v\) if

- \(\ell(\delta_x)\ne0\) implies that the class of \(x\) is \(u[m]\) for some \(u\) with
  \(\ell(u)\le\ell(v)\) (\(\ell\) is the inversion count `permutationInversionCount`), and
- \(\ell(\delta_x)\ne0\) for every \(x\) in the class \(v^{-1}[m]\).

`kpTameSupportedAt_torusEvaluationDual`: a torus evaluation \(\mathrm{ev}_b\) is supported at its
own class along \(1\).

`KPTameSupportedAt.simpleStep`: let \(m\) have trivial stabilizer, let \(\ell(vs_i)=\ell(v)+1\), and
let \(\ell\) be supported at \(m\) along \(v\) on the inducing space of the Weyl twist. Then
\(I^\sharp\ell\) is supported at \(m\) along \(vs_i\). Expand \(\ell\) in torus evaluations
(`eq_sum_torusEvaluationDual`). A row reaches only the class of its point and the image of that
class under \(s_i\), and \(\ell(su)\le\ell(u)+1\), which gives the support condition. At a point
\(x\) of the class \((vs_i)^{-1}[m]=s_i[v^{-1}[m]]\):

- a class \(u[m]\) with \(\ell(u)\le\ell(v)\) equal to \((vs_i)^{-1}[m]\) would give
  \(u=(vs_i)^{-1}\), of length \(\ell(v)+1\), since the stabilizer of \(m\) is trivial;
- so the only contribution comes from the coset of \(v^{-1}[m]\) through its Gauss term;
- that coefficient is nonzero, since \(s_i\) moves \(v^{-1}[m]\).

## The lower bound

- `smul_eq_one_of_mem_orbit`: all classes of an orbit containing a class with trivial stabilizer
  have trivial stabilizer.
- `kpFreeDotOrbitImageCount_le_finrank hn P c R v hR`: suppose that for every class \(m\) with
  trivial stabilizer, a space \(R\) of functionals contains some \(\ell\) supported at \(m\) along a
  fixed \(v\). Then \(\dim R\ge N\) = `kpFreeDotOrbitImageCount (r + 1) n c`. Choose one class in
  each free orbit (`KPWhittakerFreeOrbits`, `kpFreeDotOrbitImageCount_eq_card_freeOrbits`). The
  chosen functionals are linearly independent: the one for an orbit vanishes on the delta vectors
  of the other orbits, and does not vanish at the class \(v^{-1}[m]\) of its own orbit.
