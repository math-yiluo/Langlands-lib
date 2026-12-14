# Determination by double cosets at fixed central character

Let $K$ be compact open in a Hausdorff topological group $G$ with Haar
measure. Write $Y_g$ for the indicator of $KgK$ divided by the measure of
$K$. For a central homomorphism $\zeta\colon Z\to G$ and character $\chi$,
`HasSphericalCentralCharacter` requires a complex character $a$ of the compact
Hecke corner to satisfy $a(Y_{\zeta(c)})=\chi(c)$. Translation by normalizing
elements gives $a(Y_{\zeta(c)g})=\chi(c)a(Y_g)$.

Suppose the spherical functions with inverse central character and finite
support modulo central double cosets are spanned by cell functions at $s_i$.
Then `sphericalCornerCharacter_ext` says that two such corner characters
agree if they agree at all $Y_{s_i}$. Indeed, let $f(g)=a(Y_g)-b(Y_g)$.
If $f(g)\ne 0$, restrict the pointwise reciprocal of $f$ to the central cell
of $g$, extending by zero elsewhere. Bi-invariance and the translation formula
put this test in the stated span. But every spanning function vanishes at
$g$, since membership in its cell would imply $f(g)=0$. This contradicts
the test value. The ordinary double cosets span the compact corner, giving
equality there.

For admissible representations with a one-dimensional fixed space,
`kpSphericalCornerCharacter_central` checks the central values by translating
the unit of the corner. In the locally compact totally disconnected setting,
`equiv_of_sphericalCorner_eq` now gives equivalence of two such irreducible
representations with the indicated central action and matching scalars at
$Y_{s_i}$. Nonzero fixed vectors have the same annihilator by the scalar
formula on each fixed line. The final step is the corner determination theorem
`Hecke.nonempty_equiv_of_cornerAction_eq_zero_iff`.
