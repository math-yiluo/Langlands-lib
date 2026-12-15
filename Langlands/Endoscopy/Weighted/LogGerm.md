# Pullback of logarithmic germs and extraction of constant terms

`Langlands.Endoscopy.Weighted.LogGerm.LogGermTransferStatement` is the conjunction
of four analytic statements. This module defines them and proves their conditional
specialization to squaring on a split torus of rank one. The general statements
are left as propositions.

The source is C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1 (2016), `moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
We use II.1.1–2 (in particular the distance on p. 187), II.3.1 (pp. 276–278),
II.4.1 (pp. 300–301) and II.4.5–8 (pp. 304–309). The analytic generalization
below isolates the hypotheses used in II.4.7(5)–(6) and the final comparison
in II.4.8.

## Functions and germs

Take a characteristic-zero nonarchimedean local field $F$. We use
`Langlands.LocalField.residueNormalizedAbsoluteValue F`, so $|\pi|_F=q^{-1}$
for a uniformizer and residue cardinality $q$. In split coordinates `Torus F I`
is $A=(F^\times)^I$ for finite $I$. An integral vector $\alpha\in\mathbb Z^I$
has `eval` equal to $\alpha(a)=\prod_i a_i^{\alpha_i}$. Take a finite set $S$
of such characters. In the application these are the relative roots on the
split component $A_{\widetilde M}$.

`Permitted S α` requires an ordered family $\alpha_1,\dots,\alpha_n$ in $S$
linearly independent in $\mathbb R^I$. Its `monomial` is the complex-valued function
\[
  u_\alpha(a)=\prod_{i=1}^n\log|\alpha_i(a)-\alpha_i(a)^{-1}|_F.
\]
Ordering has no effect on the product. II.3.1 groups maximal independent sets
for each Levi by the integral lattice they generate. For the sum over all Levis
and classes we use the independent families of all lengths as in the proof of
II.4.6. We make no claim about an individual lattice class. `products` contains
the positive-length monomials and `positiveSpan` is their complex linear span.
`logSpan` adjoins the empty product $1$ before taking the span.

We use total representatives. `GenericEq S f g` means equality at every $a$
sufficiently near one with $\alpha(a)\ne1$ for every $\alpha\in S$. This specifies
the open set required for the comparison, including the case of empty $S$.
For the relative roots one can exclude $\alpha(a)=-1$ by shrinking the
neighborhood, by continuity and characteristic zero. Thus `Real.log` at zero
has no effect there. MW uses germs of almost everywhere defined functions.
Here equality of representatives in general position is an explicit hypothesis,
stronger than equality up to an arbitrary Haar-null exceptional set.
`IsLogGerm` means generic equality with some element of `logSpan`.
`HasConstantTerm S u c` means generic equality with $c+v$ for some
$v$ in `positiveSpan`. This relational definition permits transport before
uniqueness is established.

`SeparatesConstants F S` says that if $v$ in `positiveSpan` agrees generically
with a constant $c$, then $c=0$. By subtraction this makes the constant term
unique. MW II.4.6 uses $p\ne 2,3,5$ for separation in its root-theoretic
setting. The analytic implication retains separation itself as a premise.
No linear independence of the monomials is imposed. II.3.1 gives a relation
for $\mathrm{SO}(5)$ on p. 277.

## Admissible domains and estimates

`IsRadius d` requires $d\ge0$ and $d(a)\to0$ at one. MW uses $d(\exp H)=|H|$
in a local chart, which can be extended nonnegatively away from that chart.
The weaker analytic conditions allow other choices, with uniqueness stipulated
for the actual choice. For each $c>0$, intersect `domain S d c` with a
neighborhood of one to obtain the admissible domain
\[
  |\alpha(a)-1|_F>c\,d(a)\qquad(\alpha\in S).
\]
`SavingAt S d r f` means that for each $c>0$ there is $C>0$ such that
$\|f(a)\|\le C d(a)^r$ on this domain sufficiently near one. Both $C$ and
the neighborhood can depend on $c$. `Equivalent S d f g` requires this bound
on $f-g$ for **one** $r>0$ working for all $c$.
`UniqueModuloError` is the zero form of II.3.1(2) for this model of germs.
A logarithmic germ equivalent to zero vanishes generically near one.
`Expansion S d f c` supplies a representative $u$ with constant term $c$
and $f\simeq u$ in the preceding sense.

## The four assertions

1. `UnitPowerNormStatement` takes $m>0$ with $|m|_F=1$ (`UnitPower`). It asserts
   that for $x\in F^\times$ sufficiently close to one,
   \[
      |x^m-x^{-m}|_F=|x-x^{-1}|_F,\qquad |x^m-1|_F=|x-1|_F.
   \]
   The first identity underlies II.4.7(5). The second is its counterpart for
   the domain inequalities. Factoring the two differences gives respectively
   the factors $\sum_{j=0}^{m-1} x^{m-1-2j}$ and $\sum_{j=0}^{m-1}x^j$.
   Both take value $m$ at one and hence have absolute value one nearby.
2. `LogPullbackStatement` uses a continuous homomorphism $\xi:A\to A'$ of
   split torus point groups. `RootPullback` supplies for every $\alpha'\in S'$
   a root $b(\alpha')\in S$ and a `UnitPower` $m(\alpha')$ such that
   $\alpha'(\xi(a))=b(\alpha')(a)^{m(\alpha')}$ for all $a$. The functions
   $b,m$ are unconstrained outside $S'$. Every permitted family must remain
   permitted after applying $b$. The conclusion gives eventual equality of
   each pulled-back monomial with the corresponding source monomial, membership
   of pulled-back logarithmic germs in the source space, and preservation of
   `HasConstantTerm` with the same $c$. Indeed, the second scalar identity
   ensures that source points in general position sufficiently near one map to
   target points in general position. The first compares the factors, and
   positive lengths stay positive. With separation on both sides this expresses
   compatibility of the projections to constants.
3. `ErrorPullbackStatement` assumes continuity of $\xi$, the two `IsRadius`
   conditions and `Controls`. The latter gives a $K>0$ with $d'(\xi(a))\le Kd(a)$
   near one and, for each $c>0$, a $c'>0$ such that near one the source domain
   for $c$ maps into the target domain for $c'$. The assertion preserves
   `SavingAt` for every $r>0$ with the same exponent, as suggested by the
   bound $C K^r d(a)^r$. Applying it to a difference transports equivalence
   as in II.4.7(6). These hypotheses suffice without further root data.
4. `ConstantExtractionStatement` assumes `IsRadius`, `UniqueModuloError` and
   `SeparatesConstants` on the common torus. If $f,g$ have expansions with
   constants $c,e$ and `GenericEq S f g`, then $c=e$. Indeed the difference of
   the two logarithmic representatives is equivalent to zero, using the smaller
   of the exponents after shrinking to $d\le1$. Uniqueness gives generic equality
   of the representatives and separation identifies the constants. This uses
   no limit of $f$ or $g$ at one.

## Rank-one check

`rankOneRoots` consists of $1,-1$ in the character lattice of $F^\times$.
`rankOneRadius_spec` uses `residueNormalizedMetric` to verify the radius
conditions for $d(x)=|x-1|_F$. For $|2|_F=1$, `squareRoots` checks the root
comparison for $\xi(x)=x^2$, $b=\mathrm{id}$ and $m=2$ by commuting powers.
`squareControls` applies `UnitPowerNormStatement` to both characters, giving
$K=1$ and $c'=c$. `rankOneSquare` assumes the conjunction of the four
statements and `UnitPower F 2`. It checks that the positive singleton family
is permitted and obtains $u_{(1)}(x^2)=u_{(1)}(x)$ near one. It also transports
an expansion for $f$ to $f\circ\xi$ by pulling back both its representative and
its error. Given uniqueness and separation, expansions for $f,g$ with constants
$c,e$, and generic equality $f(x^2)=g(x)$ near one, it concludes $c=e$.

## Geometric inputs for MW II.4.8

In the unramified, large residue characteristic setting of II.4.1 with
hyperspecial mass one, take a stable geometric distribution $\delta'$ and compare
\[
 f(a)=r^{\widetilde G,E}_{\widetilde M}(\mathbf M',\xi(a)\delta',\widetilde K),
 \qquad g(a)=r^{\widetilde G}_{\widetilde M}(a\,\mathrm{transf}(\delta'),\widetilde K).
\]
The two constants must be supplied as the corresponding **unshifted** distribution
values. The module leaves the following applications to the geometric theory.

* II.4.7(1)–(2) uses the $\rho_J$ expansion and II.4.1(1) to give the expansion
  for $g$. II.4.7(3) gives stable expansions by recursion in the quasi-split
  inner case. II.4.7(4) uses the endoscopic sum to obtain the expansion for $f$.
  Each summand needs the appropriate root comparison, including independence,
  unit exponents $n_\beta$ or $2n_\beta$ from twist orbits, and distance and
  domain control. The geometric construction and summation are additional inputs.
* II.4.5(3) on equisingular supports, the decomposition of the generic shift
  and $\mathrm{transf}(\xi(a)\delta')=a\,\mathrm{transf}(\delta')$ supply the
  generic equality used in II.4.8. One must verify these facts on the stated
  general-position set for the chosen representatives.
* The uniqueness and separation inputs from II.3.1(2) and II.4.6 must hold
  for the chosen root system, distance and notion of generic equality.

Thus the consequence for geometric distributions depends on the germ theorems,
transfer and these analytic inputs. This module states the analytic implications
separately from the weighted fundamental lemma itself.
