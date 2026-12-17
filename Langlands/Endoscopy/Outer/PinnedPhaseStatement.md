# Calibration on the torus of the pinning

`Langlands.Endoscopy.Outer.PinnedPhaseStatement` is a criterion for the
three split values in `PureTransferStatement`. It handles a phase left
undetermined by a comparison of *absolute values*. All evaluations of the
individual factors and all split orbital formulas below are hypotheses.

## Which product is evaluated

`WhittakerFactors` has arguments $t$ on the endoscopic side and $\delta$
on the twisted side. Its values are only used on related pairs. Write
$I=\Delta_I^{\rm new}$, $II=\Delta_{II}$, $III=\Delta_{III}$ and
$e=\epsilon_L(V,\psi)$. `weight` is
$$
 e(I\,III)^{-1}II \quad\text{for the prime convention},\qquad
 e I\, II^{-1}III \quad\text{for the D convention}.
$$
These are Kottwitz–Shelstad's corrected Whittaker formulas (5.5.2) and
the second line of (5.5.1) with $\Delta_{IV}$ removed. Use them with
normalized orbital functions and the corresponding centralizer measures,
as in Varma (3.5) and the proof of Lemma 6.7.

For ranks $a,b$ fix a sequence of related pairs $(t_k,\delta_k)$ and a
sequence $z_k$ in $(F^\times)^{a+b}$ tending to one. `Pinned` specifies
the following evaluations. Their motivation is the pinned outer automorphism
of $\mathrm{SO}_{2(a+b+1)}$ and the endoscopic group
$\mathrm{Sp}_{2a}\times\mathrm{Sp}_{2b}$.

* The epsilon quotient is $E(a+b)/(E(a)E(b))$, where $E$ takes sums to
  products. Indeed in the character space of the pinned torus the involution
  negates the last coordinate, leaving $a+b$ fixed coordinates. Galois acts
  trivially on those coordinates even for the nonsplit quadratic plane.
  The two symplectic tori are split. Thus the three representations for this
  quotient are sums of trivial characters and $E$ is the local constant of
  that many copies of the trivial character.
* Eventually $I=1$. For the torus and Borel of the pinning one can use
  $h=1$ in the twisted splitting invariant. The Weyl cocycle is trivial and
  the inversion set empty, so the class paired with the endoscopic element
  is trivial.
* Eventually $II$ is a finite product of trivial characters evaluated at
  units of the field (nonzero field elements). The restricted roots on the
  fixed split torus are individually defined over $F$. There are no symmetric
  Galois orbits, so one can take trivial $\chi$-data. The root arguments,
  including reciprocals for denominator terms, do not affect this product.
* Eventually $III=\chi(z_k)$ for a torus character constant near one.
  In the absolute invariant of Kottwitz–Shelstad §5.3, take the twisted
  element $z_k\epsilon$ on the pinned torus and its torus norm. The
  conjugator is one, so the Galois cocycle is trivial and the remaining
  component is the torus point paired with its norm. This map of the split
  torus into the hypercohomology group is multiplicative. Restriction of the
  pairing gives the character in the hypothesis. This allows ramified
  characters in the embedding.

## From the product to the leading germs

In addition to `Germs.Laws`, `SplitFormula` requires that on the given split
ray the orbital function of each Lie test eventually equal the chosen
regular nilpotent integral plus the other regular integrals (a fixed subset
of `other`), all multiplied by the specified weight. On the targets the
weight is one. On the source it is `weight` on the given pairs. In the
intended application this uses the split Shalika formula on the connected
centralizer and on the factors, with the source weighted by the **group**
transfer factor under descent. For the split torus the rational class in
the Lie stable class is unique. The hypothesis concerns the Lie sum
corresponding to the neighborhood of the pinned involution. It does not
assert uniqueness of the rational class in the whole twisted group.

The conclusion gives eventual weight one and all three leading germs equal
to one at `split`. Multiplicativity cancels the epsilon quotient. Smoothness
at one and convergence imply that the character eventually takes the value
one. Together with the other two evaluations this works in either convention.
For each family use a separating test from `Laws`. Far enough on the ray,
the expansion and the split formula agree. Only the chosen regular term
survives. Its nonzero mass cancels, and degree-zero homogeneity gives the
value at `split`. No bound on the conductor or on the residual characteristic
is used.

## Sources

* R. Kottwitz and D. Shelstad, *Foundations of twisted endoscopy*,
  Astérisque 255 (1999), `kottwitz-shelstad-1999-foundations-twisted-endoscopy`,
  SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`,
  §4.3 pp. 35–37, §5.3 pp. 62–65 and (5.5.1) p. 71.
* R. Kottwitz and D. Shelstad, *On splitting invariants and sign conventions
  in endoscopic transfer*, arXiv:1201.5658v1, `kottwitz-shelstad-1201-5658-v1-pdf`,
  SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`,
  §§2.1–2.2 pp. 3–5, §3.4 p. 7 and (5.5.1)–(5.5.2) p. 15.
* S. Varma, *On descent and the generic packet conjecture*, Forum Math.
  29 (2017), `varma-descent-generic-packet-2017-pdf`,
  SHA-256 `e906413801aee07fff242bd82c757bdd4cfa6741a8190dffd219db63d289199a`,
  (3.5) p. 119, Proposition 3.21 p. 125, Lemma 6.7 p. 146 and Remark 6.23
  p. 151. Proposition 3.21 alone specifies the absolute value of a scalar.
  The split evaluation above uses additional hypotheses.
