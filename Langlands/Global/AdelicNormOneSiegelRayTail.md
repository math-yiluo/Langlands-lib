# Local mass along a norm-one Siegel ray

Both estimates use a connected reductive group over a number field with
algebraic Siegel data for its minimal parabolic. For
`NormOneSiegelRayTailStatement`, also fix a closed matrix embedding into
`GL_N` with `N ≥ 1`. Let `r` be a positive torus point whose nonnegative
integer powers lie in the weak Siegel chamber of threshold one and whose
logarithm at one simple root is positive.

Let `f` be a nonnegative measurable density on the norm-one adelic group
that is left invariant under its rational subgroup and has finite integral
with respect to quotient Haar measure. For each fixed compact set `S`,
the integral of `f` over the left translate of `S` by the image of `r^n`,
divided by the full minimal-parabolic modulus at `r^n`, tends to zero as
`n` tends to infinity.

Height minimality for positive torus points gives a uniform lower bound on
the quotient height of their compact right translates. The growth of the
chosen simple-root logarithm makes these translates escape to high quotient
height. Folding a torus translate of the compact set into that region of the
quotient costs at most a constant times the Siegel modulus by the sharp
rational conjugate count. The density measure of the region tends to zero by
continuity from above applied to its finite total mass.

The folding bound `exists_lintegral_torus_mul_le_siegelModulus` fixes the
connected reductive group and its algebraic Siegel setup over the number
field. A compact subset of the norm-one adelic group and a positive chamber
threshold determine one constant. At every positive torus point of that
chamber, the Haar integral of a nonnegative measurable rational-invariant
density over the translated compact set is at most that constant times the
full minimal-parabolic modulus at the point times the density integral on
any measurable quotient region containing the image of the translate.
The whole norm-one rational quotient can serve as that region.

This localization of the Siegel folding argument uses height minimality
from Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series*
(1995), I.2.2(vii), pp. 20–21, and the use of square integrability on the
maximal-root region in I.4.11, pp. 75–77. The registered files are
`moeglin-waldspurger-1995-growth-and-constant-terms`, SHA-256
`296dcb3e7170bb0c2689cf0c79136a43cd86976df2b4c51f027cf9365f7fe988`, and
`moeglin-waldspurger-1995-upper-bounds-constant-term`, SHA-256
`a72fe12ffc7707cc35e91375a8fc9dc62c35570afbbb061c0e7ff6db99a90d3d`.
The lattice count used here is `siegelRationalConjugateCounting`.
