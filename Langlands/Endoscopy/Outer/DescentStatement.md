# Descent of a single tensor

`Langlands.Endoscopy.Outer.DescentStatement` is an internal implication
from Lie matching and local character expansions to simultaneous trace
identities on three finite families. It keeps the Jacobian in the relation
between a group trace and a Lie expansion. This matters for the outer coset
in even dimension over dyadic fields.

## Data

Use the three families of `PureTransferStatement`. Assume its conclusion
for these families. Thus the starting tensor consists of Lie tests with
prescribed **nilpotent** integrals. Take three `Chart`s, one for each Lie
space, with common parameter type $Q$ for the group comparisons. Each has a
group test type, a normalized orbital function on $Q$ for each test, Fourier
transform and inverse on Lie tests, a contraction $S_n$ and a lift $L$. Write
$T_n f=L(S_n f)$. Only the behavior of $L$ on sufficiently contracted tests
matters. The following are hypotheses.

* `FourierTransfer` says that applying all three inverse transforms preserves
  matching on the Lie algebras.
* `Laws` requires a nonzero scalar $d$ (`jacobian`), Fourier inversion in
  the order $\mathcal F\mathcal F^{-1}$, invariance of the chosen
  $M\mathcal F$ under $S_n$, and homogeneity of each $M_j\mathcal F$ under
  $S_n$. The latter scalars may depend on $j,n$.
* For each fixed test, eventually in $n$, `Inside` identifies the group
  orbital function of $T_n f$ at $t$ with the Lie orbital function of $f$
  at $r$ times `scale n` whenever `coord n t = some r`. The three charts
  use the same coordinate map. The source scale is the product of the target
  scales. For each fixed triple of tests, eventually `Outside` requires
  vanishing on the source and on at least one target at each $t$ with
  `coord n t = none`. The source tests must eventually satisfy `supported`.
* For each evaluation $\Theta$ in each finite family, `Expands` requires
  coefficients, independent of $n,f$, giving for each fixed $f$ eventually
  $$
  d\,\Theta(T_n f)=d\,a\,M(\mathcal F S_n f)
       +\sum_j a_j M_j(\mathcal F S_n f).
  $$
  Here $a$ is the specified value for that evaluation. This is an expansion
  for arbitrary Lie tests, separately on each side.

## Result and derivation

There exist three group tests, supported as required on the source, matching
at every $t$, on which every evaluation has its specified value. Indeed take
the inverse transforms of the three isolating tests. They still match, and
the Fourier transforms after contraction have chosen integral one and all
other integrals zero. In the expansion only $d\,a$ survives, so cancellation
of $d$ gives the value $a$. Finiteness permits a common depth for all
evaluations and for support and all orbital formulas. The inside formulas
give matching by multiplication of the scales. Outside, both sides vanish.

## Normalizations motivating the hypotheses

On a Lie algebra of dimension $N$ and rank $r$, take
$S_n f(X)=|\lambda|^{-(N+r)/2} f(X/\lambda)$ for $\lambda=\varpi^{2n}$.
Fourier change of variables gives
$|\lambda|^{(N-r)/2}\widehat f(\lambda Y)$. With orbital measure of
homogeneity half the orbit dimension, this gives weight one on the regular
nilpotent orbit of dimension $N-r$. The discriminant square root on regular
semisimple elements contributes $|\lambda|^{(N-r)/2}$ to the orbital
function at $\lambda X$ relative to $X$, giving `scale` $|\lambda|^{-r}$
for unchanged centralizer measures and square-invariant transfer weights.
Ranks add for the comparison of type $B_{a+b}$ with $C_a,C_b$.

For the twisted lift the model is Varma's identification by **normalized**
orbital functions (Proposition 3.9). His (4.4) takes the dual identification
to the Lie character expansion by multiplication by
$d=D(\theta)^{-1/2}D_T(\theta)^{1/2}$. The regular Whittaker coefficient
formula in Theorem 5.30 has the same factor when
$D_{\mathfrak g_Y}(\theta)=D_T(\theta)$. In the ordinary case $d=1$.
This explains the two appearances of $d$ in `Expands`. The statement
does not assert any of the analytic inputs, the vanishing of coefficients
in nongeneric representations, or a value for the transfer phase. A phase
in descent has to be included in the source Lie orbital function and hence
accounted for in its split calibration.

S. Varma, *On descent and the generic packet conjecture*, Forum Math. 29
(2017), `varma-descent-generic-packet-2017-pdf`, SHA-256
`e906413801aee07fff242bd82c757bdd4cfa6741a8190dffd219db63d289199a`.
See Notation 2.1 pp. 114–115, Proposition 3.9 p. 120, (3.22) p. 125 and
Lemma 3.26 p. 126, (4.4) and Notation 4.14 p. 129, Theorem 5.30 and
Remark 5.33 pp. 143–144, Proposition 6.8 with proof pp. 146–147 and
Remark 6.10 p. 147. The finite-family and product assertion here is derived
from the displayed hypotheses.
