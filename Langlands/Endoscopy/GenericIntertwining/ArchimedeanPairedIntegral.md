# The Weyl integral of a pair of constituent values

This is a change of variables for the full even orthogonal operator of
AGIKMS (arXiv:2410.13504v3, §1.7 and Appendix A.6), derived in the
inverted section convention. It permits reconstruction from one
constituent even when reflection exchanges constituents.

For a projected section $f$ with two independent component charts and
continuous linear maps $L,J$ into a complete coefficient space,
`pairValues` is the function

$$g\longmapsto Lf(g)+Jf(g\epsilon).$$

Suppose the special Weyl operator $T$ realizes the absolutely convergent
integral. Assume reflection stabilizes the special pairs, sends the
representative $w$ to $wm$ with $m$ in the source zero Levi, and preserves
the quotient measure. `WeylReflection.map_eq` gives the last condition
for the compatible Haar data specified there.

`WeylReflection.paired_inc` proves the full `IntegralAt` assertion for
this function, with the pushed quotient measure. Write $Y$ for the lift
of $T$ on the two independent charts and $\sigma$ for the special
coefficient. The answer is

$$L(Yf)(g)+J\sigma(m^{-1})(Yf)(g\epsilon).$$

On the chart indexed by $b$ at $x$, the first integrand is the special
kernel there. In the second integrand change the radical variable by the
reflection and use the opposite chart at $\tau x$. The relation
$\tau(w)=wm$ introduces the right factor $m$, hence the inverse action on
values. Invariance of the quotient measure preserves integrability and
the integral. The two continuous linear maps commute with Bochner
integration, and the quotient homeomorphism gives the full integral.

`WeylReflection.paired_outer` gives the same description for
$i(w)\epsilon$ after moving the input to the reflected special data. In
that formula $Y$ is the outer lift and the correction acts through the
reflected coefficient. The two occurrences of $\epsilon$ cancel in the
second input value.
