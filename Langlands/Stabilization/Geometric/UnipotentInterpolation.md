# Interpolation of rational unipotent orbital integrals

The independence argument for the unipotent expansion in Arthur,
*A measure on the unipotent variety*, Theorem 8.1 (p. 1269 and the
extension on p. 1273), uses ordinary orbital integrals. The following
criterion concerns tests with a central character. It uses the ratio of
measures in *A stable trace formula I. General expansions*, (1.4), and
the rational equivalence relation of §2.

Fix hyperspecial levels outside $S$, a distribution basis, and a finite
family of unipotent lifts with quotient measures. Let $I_b(f)$ be the
orbital integral of lift $b$ and let $r_b$ be its nonzero ratio to the
basis distribution. Write $u_b$ for the local conjugacy class over $S$
of its rational unipotent factor, tagged by the global component.

`UnipotentInterpolationStatement` says that one test realizes all the
values $I_b(f)=c_b$ exactly when
$$
  u_b=u_{b'}\quad\Longrightarrow\quad c_b/r_b=c_{b'}/r_{b'}.
$$
Thus the values can be prescribed arbitrarily for distinct labels. In
that case, suppose a family of functions $J_b$ on a set $X$ matches
these integrals in the sense that for each test $f$ some $d\in X$
satisfies $J_b(d)=I_b(f)$ simultaneously for all $b$. Then the $J_b$
are linearly independent. This conclusion applies to the diagonal
family of ordinary orbital integrals in `UnipotentRawExpansion` once
the matching and distinctness hypotheses are established. It asserts
neither matching nor independence of the off-diagonal weighted terms.
