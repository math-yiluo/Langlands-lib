# The Levi component sum on the split side of a wall

Let $M$ be the norm-one Levi, $H=M^\circ$, $C$ the coroot sign and
$U=H\langle C\rangle$. For a function $\theta$ on $H$ and $x\in H$,
`wallLeviComponentSum` is

$$\sum_{q\in M/U}\theta(r_q^{-1}xr_q),$$

using the compact normalizer section for the Levi Cartan. The quotient
removes the duplication of Cartan actions due to the central sign.

Assume the ambient group is connected, the real root has compact inverse
Cayley Cartan and the parabolic has the specified split part. Take adjacent
positive systems differing by the root with the prescribed coroot generator.
For a parameter on the inverse Cayley Cartan, suppose $\theta$ satisfies the
compact Cartan character formula on $H$ with the transported parameter and
positive roots. `wallLeviComponentSum_formula` identifies the full Levi Weyl
sum with the displayed sum multiplied by the square root of the absolute
Levi discriminant at a regular Levi Cartan exponential. It applies
`fullCompactCharacterSum_eq_connected` using the stabilizer, quotient and
adjoint action lemmas of `CayleyLeviComponents` and the positivity theorem
of `CayleyLeviPositive`.

`inducedCharacter_eq_adjacent_of_connected` uses this identification in
`inducedCharacter_eq_adjacent_of_fullCompact`. Under that theorem's ambient
real-points, basic induction, limit, character, wall and scalar action
assumptions, it suffices that the inducing character on regular elements of
$H$ is the component sum of $\theta$ with the indicated compact formula.
It follows that for all sufficiently small wall tangents and all positive
ray coordinates the induced character equals the sum of the two adjacent
limit densities. The equality of the inducing character with the component
sum is a hypothesis here.
