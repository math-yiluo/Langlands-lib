# The adelic root-power element is the power coroot lift

This module concerns the Kazhdan–Patterson adelic cover
\(\widetilde{GL}_r(\mathbb A_K)\) of a number field \(K\) containing the
\(n\)-th roots of unity, built from Weil–Hilbert symbols as the
restricted product cocycle data `kpNumberFieldAdelicCocycleData`. Its
local factor at a place \(v\) is built from the pushout of the
Steinberg extension of \(\mathrm{SL}_{r+1}(K_v)\)
(`typeASteinbergProjection`) along a supplied homomorphism \(\rho_v\)
from the kernel of the Steinberg projection to \(\mu_n\), pulled back to
\(\mathrm{GL}_r(K_v)\) along the bottom-right determinant embedding
\(g\mapsto\operatorname{diag}(g,\det g^{-1})\) (`determinantEmbedding`).
The module identifies the adelic root-power element with a value of the
canonical adelic coroot lift.

The two root-power identities assume that the kernel maps match the
place pairing \(H_v\) (`kpNumberFieldPlacePairing`): for every place
\(v\), every root \(\alpha\) of \(\mathrm{SL}_{r+1}\)
(`TypeARoot (r + 1)`) and all \(a,b\in K_v^\times\),
\[
\rho_v\bigl(D_\alpha(a,b)\bigr)=H_v(a,b)^{-1},
\]
where \(D_\alpha(a,b)\) is the Steinberg coroot defect
`typeASteinbergDefect α a b` (hypothesis `hcoeff`). Both the diagonal
formula for the cocycle in Bruhat coordinates and the Bruhat image of
the canonical coroot word at a power, used below, are Library results
stated under this hypothesis; for other kernel maps the cocycle on the
torus is in general different.

## Statements

- `kpSignMatrix_coordinate_of_adelicProjection_eq`: let
  \(x\) be an element of the adelic cover (the extension of the
  restricted product of the local groups \(GL_r(K_v)\)) whose projection
  to \(GL_r(\mathbb A_K)\) is the rational sign matrix
  `kpSignMatrix K i`. Then at every place \(v\) the local coordinate
  `x.right v` of its projection is the diagonal matrix with \(-1\) at
  \(i\) and \(1\) elsewhere. The proof reads the matrix entries through
  the homeomorphism between the restricted product of local general
  linear groups and \(GL_r(\mathbb A_K)\).
- `WeilHilbertSymbol.kpNumberFieldPlacePairing_swap` and
  `WeilHilbertSymbol.kpNumberFieldPlacePairing_neg_self`: the local
  pairing at a place is skew-symmetric and satisfies \(H(a,-a)=1\).
  Both come from the corresponding laws of the place Steinberg symbol
  `placeSteinbergSymbol`.
- `WeilHilbertSymbol.kpNumberFieldLocalBruhatEquiv_right`: the change
  `kpNumberFieldLocalBruhatEquiv` from the local cover to normalized
  Bruhat coordinates lies over the identity of \(GL_r(K_v)\).
- `WeilHilbertSymbol.kpLocalCorootLift_rootPower` (under `hcoeff`): at
  every place, for
  the canonical coroot word \(m\) at \(a\in K_v^\times\) of a pair
  \(i\ne j\) and any \(y\) over the local sign matrix at \(i\),
  \[
  m^n\,[m,y]^{\binom n2}=\text{the canonical coroot word at }a^n .
  \]
- `WeilHilbertSymbol.kpRootPowerLift_eq_kpAdelicCorootLift` (under
  `hcoeff`): for every idele \(x\) and \(i\ne j\),
  \[
  \text{`kpRootPowerLift D₀ (kpSignMatrix K i) (kpCorootMatrix i j x)`}
  =\text{`kpAdelicCorootLift D₀ hij (x ^ n)`}.
  \]
  The left side is \(m^n[m,m']^{\binom n2}\) for lifts \(m\) of the
  coroot matrix \(\alpha^\vee(x)\) and \(m'\) of the sign matrix at
  \(i\), where \(\binom n2=n(n-1)/2\).

## Proofs

The local identity is transported along the Bruhat coordinate change,
which is a group isomorphism over the identity. In those coordinates,
by `hcoeff`, the cocycle on diagonal matrices is the torus pairing of
the place pairing (`kpNumberFieldLocalBruhatCocycle_diagonal`), and the
canonical coroot word at \(a^n\) becomes the section with trivial
coefficient at \(\alpha^\vee(a)^n\)
(`kpLevelNormalizedBruhatEquiv_powerCoroot`). The identity then follows
from `kpDiagonalCover_rootPower_kpRootDiagonal` of the module
`KPExceptionalGlobalizationLocalRootPower`, with the skew-symmetry and
\(H(a,-a)=1\) above.

For the global identity, `exists_kpAdelicCorootLift_family` writes the
coroot lifts at \(x\) and at \(x^n\) as images of restricted families
whose component at each place is the local canonical coroot word.
`kpRootPowerLift_eq` computes the root-power element with these lifts and
the image of any restricted family over the sign matrix. The map from
restricted families to the adelic cover is a homomorphism, so both sides
are images of restricted families. These agree at every place by the
local identity, using `kpSignMatrix_coordinate_of_adelicProjection_eq`
for the sign component.

## Use

Kazhdan and Patterson evaluate the local and adelic root and exceptional
characters on the distinguished section at the powered coroot
\(\alpha^\vee(x)^n\) (§I.1, p. 59; §I.2, p. 62; §II.1, p. 110). The
Library's root-power element `kpRootPowerLift` is instead the expression
\(m^n[m,m']^{\binom n2}\) in arbitrary lifts \(m,m'\), which does not
depend on the choice of lifts. Under `hcoeff`, the identity above
equates this expression with `kpAdelicCorootLift` at \(x^n\). This
lift is the image of a restricted representative whose component at
each place is the canonical local coroot word at the powered coroot
(`exists_kpAdelicCorootLift_family`), and these words correspond to the
sections with trivial coefficient in Bruhat coordinates. So the root-power element at \(x\) depends only on
\(x^n\). The Library proves `kpAdelicCorootLift` continuous
(`continuous_kpAdelicCorootLift`) for any topologies making the local
covers topological groups such that each local projection to
\(GL_r(K_v)\) is a local homeomorphism, the lifted level is open at
almost all places, and the coefficients are killed by \(n\).

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770):
§I.1, p. 59, defines the evaluation on the distinguished section at a
powered element; §I.2, p. 62, specializes it to a coroot, and p. 71
imposes the local exceptional condition; §II.1, p. 110, gives the adelic
powered-section formula, and p. 113 the adelic exceptional condition.
The arbitrary-lift expression `kpRootPowerLift` is the Library's
formulation; the identification proved here with the canonical coroot
lift at the powered coroot is derived, not taken from the paper.
