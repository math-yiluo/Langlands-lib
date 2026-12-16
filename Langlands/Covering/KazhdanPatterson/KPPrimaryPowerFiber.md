# Primary conjugacy classes over a power

Mezo, *Comparisons of general linear groups and their metaplectic
coverings I*, §9, (29), Lemma 9.1 and Proposition 9.1, pp. 132–133,
uses ellipticity of the semisimple part in grouping the geometric sum
by powers. Here we work over a single field with the algebraic condition
`KPPrimary`, which holds in particular for a characteristic polynomial
that is a power of an irreducible polynomial. We use conjugacy over the
base field throughout.

## Fibers

Let $F$ have characteristic zero and contain a primitive $n$-th root of
unity. Assume $n,r>0$ and `KPMezoAssumptionOne n r c`. For a primary
$x$ in $\mathrm{GL}_r(F)$, `KPPrimary.mem_power_adjoin` puts $x$ in
$F[x^n]$. Indeed the characteristic polynomial power criterion gives a
polynomial root $w$ of $x^n$, and `KPPrimary.scalar_mul_of_polynomial`
expresses $x$ as a scalar multiple of $w$. Thus every element commuting
with $x^n$ commutes with $x$.

`primaryPowerClassFiber n g` consists of the conjugacy classes of primary
matrices whose $n$-th powers are conjugate to $g$. For $g=x^n$ the map

$$a\longmapsto [ax],\qquad a\in\mu_n(F),$$

is a bijection onto this set (`KPPrimary.powerClassEquiv`). Indeed a
conjugation between two translates fixes $x^n$, hence $x$, so their
scalars coincide. Conversely conjugate any primary root class to have
power $x^n$. Since $x$ itself is a polynomial root, this representative
is a scalar translate of $x$. This proves `KPPrimary.isConj_pow_iff`
and gives exactly $n$ classes. The complete power fiber may also contain
classes without a primary representative.

## Summation

`KPPrimary.tsum_powerClass` restricts the full sum over a power fiber
to $\mu_n(F)$ for complex weights supported on primary classes. For
number fields, cover data $C$ and $r>1$, `C.primary_good_iff` identifies
primary elements with good rational lift as precisely the powers of
primary elements. The forward implication uses a polynomial root, which
inherits the primary condition.

`C.hasSum_primary_of_power` assumes a convergent class sum with primary
support and a second weight supported on good primary classes. If for
every primary $x$ the sum of the first weights at $[ax]$ equals the
second weight at $[x^n]$, the second class sum converges to the same
value. The proof groups the first sum by its power class. Outside the
image of the primary classes, both weights in the grouped equality are
zero by support. The identity of the weights on the image is a hypothesis.
