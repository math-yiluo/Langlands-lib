# Translated frame sections and their real volume coefficients

Let $b$ be the real extension of a symmetric rational level $a$, with $b$
invertible, and let $e$ identify a finite dimensional real normed space $S$
linearly with the skew subspace. The same isometry translates the two sections
of `HermitianBallSections`. Namely, `frameBallTranslation` is the radical
isometry with shift $-b^{-1}$ and zero skew parameter. It sends
$(x,y,z)$ to
\[
 (x-b^{-1}z,\ y+x-\tfrac12 b^{-1}z,\ z).
\]
The formula follows from symmetry of $b$ and the radical action. Both base
vectors now have middle coordinate one, so both are in the real level chart.

Assume the real level chart preserves the specified product measures.
`hasRealFrameBall_nullSection` gives the leading coefficient
`frameBallFactor` for the translated null section evaluated on $(0,1,0)$.
`hasRealFrameBall_unitSection` uses a line family starting at the identity
with strict derivative $z\mapsto b^{-1}e(z)$ and gives the coefficient
$|\det L_b|$ times the same factor for the translated unit section evaluated
on $(1,0,0)$. Here $L_b$ denotes left multiplication on the real algebra.
Both results include the level neighborhood filter and measurability of the
images of sufficiently small positive balls.

Preservation of the pairing gives the two level equations. Translating the
evaluation derivatives by the displayed linear map supplies precisely the
shear terms in `hasRealFrameBall_null` and `hasRealFrameBall_unit` from
`HermitianFrameBall`.
