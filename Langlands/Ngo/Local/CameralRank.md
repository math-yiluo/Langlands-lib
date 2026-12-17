# Toric rank drop on the normalized cameral group

`CameralRankStatement` states the toric rank calculation in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, p. 49, following
Corollary 3.8.3, with the conductor of (3.7.4).

Take a reduced root datum with base in good characteristic over an
algebraically closed field \(K\), and an arc \(a\) with nonzero
discriminant. Fix a free geometric generic lift \(x\) of the arc. Let
\(H\) be an affine commutative group over the power series disc representing
the fixed Weil functor for the **normalized** cameral cover and the
character lattice \(X\). The assertion in the extended natural numbers is

\[
   \operatorname{splitRank}(H_K)+c(a,x)=\operatorname{rank}_{\mathbb Z} X .
\]

`specialFibre` is the pullback along the constant coefficient map.
`isAffine_specialFibre` follows by base change of affine schemes, and
`specialPointsIso` transports a representing isomorphism to that fibre
by restricting the test algebras.

The mathematical reduction uses the closed point given by the branch
of the normalization at \(x\). Its stabilizer is the inertia image, and
its translates exhaust the fibre on geometric points. `FixedWeil.RankStatement`
then gives the rank of the norm image lattice. The equality
`conductor_add_normRank` identifies the complementary summand with the
conductor because the order of the inertia image divides the Weyl group
order. This module states the geometric rank formula and supplies the
special fibre constructions.
