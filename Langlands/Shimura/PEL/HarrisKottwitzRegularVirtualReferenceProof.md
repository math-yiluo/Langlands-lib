# The rational virtual reference for a regular Harris similitude

`harrisKottwitzRegularVirtualReference` proves
`HarrisKottwitzRegularVirtualReferenceStatement`. Assume division and
`VirtualReferenceConditions` for a rational similitude $\gamma$ at period
$r$. The resulting `VirtualReference` has the prescribed rational action,
multiplier, adjoints, joint commutant and unpolarized away Tate comparison.
The construction follows Kottwitz, *Points on some Shimura varieties over
finite fields* (1992), §§10–11, pp. 408–412, and §18, pp. 437–439.

## Recovering the original period

Write $g$ for the underlying unit and $M=K[g]$ for the similitude field.
`virtualSimpleAction` supplies a virtual twist carrying $M$ with $g$ acting
by virtual Frobenius and with $M$ its own centralizer. Its construction
uses `virtualSimilitudeAction`. The lattice bounds and ellipticity allow
`virtualReferencePower` to write $g^s=\pi t$ for some positive $s$, with
$\pi$ an ordinary Weil number for $p^{rs}$ and $t$ a unit above $p$.
In a complex embedding, `virtualRootTwist` takes an $s$-th root $\alpha$
of $\pi$. Every conjugate has absolute value $p^{r/2}$. The ratio of the
image of $g$ to $\alpha$ is an eigenvalue of a matrix invertible over
$\mathbb Z_{(p)}$. Thus ordinary Honda–Tate existence applies over the
field of order $p^r$. Twisting a power by this matrix and extracting the
factor for the minimal polynomial of $g$ recovers the required generator.
The field action and geometric base change retain this period.

For the multiplicity, the existential matching norm and regularity give a
cyclic norm in the scalar extension of $M$ by `virtualRegularFieldNorm`.
`virtualPadicCommutant` uses the norm to correct semilinear Frobenius on the
rational Dieudonné space and descend a faithful representation of the
extended field centralizer of dimension twice the geometric dimension.
`virtualMultiplicityOne` compares this dimension with the one from the
away Tate centralizer. The resulting local matrix descriptions imply
splitting over $M$ by the number field Brauer theorem. A matrix idempotent
cuts out the required factor.

## The two actions

Regularity gives the polynomial description of the centralizer of $g$ in
$A$ by `exists_sum_pow_of_commute_regular_division`. Now `virtualBimodule`
takes the power indexed by a right $M$-basis of $A$. Its two commuting
actions agree on $K$, and in away Tate coordinates they are left
multiplication by $A$ and right multiplication by $M$. The field image is
the joint centralizer of the left action and virtual Frobenius. The proof
translates the centralizer equations into the composition convention of
`VirtualDatum.Intertwines`. The dimension calculation is
$2\dim Y=[K:\mathbb Q] n^2=2[E:\mathbb Q]n^2$.

## Polarization and multiplier

Choose a dual witness and use the Mumford map of an ample line bundle for
an initial polarization. Apply `virtualPolarize` twice, as a rational
averaging argument for the compatibility of the two adjoints on p. 439.
For the left action, `harrisHodgePELAlgebra_isPositive` implies positivity
of the rational regular trace form of the skew-twisted involution. For the
field action, `virtualReferenceConjugation` identifies the original
involution on $M$ with complex conjugation in every embedding. The field
trace of $xj(x)$ is therefore the sum of the squared absolute values of
the images of $x$, positive for $x\ne0$. The second averaging preserves
the first adjoints since the actions commute.

Finally $g j(g)$ is the rational multiplier of $\gamma$. The field is
commutative, so the product in the other order has the same value. By
contravariance of the dual map the adjoint identity makes pullback by
virtual Frobenius scale the polarization by this full multiplier, including
the given prime-local unit. These data define the reference without a
choice of polarized local realization.
