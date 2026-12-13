# Fixed polar directions on an elliptic Cartan

`eq_zero_of_fixed_ellipticCartan` concerns the locus of Bouaziz,
*Intégrales orbitales sur les groupes de Lie réductifs* (1994), §3.2,
printed pp. 579–580. In the Library convention the noncompact imaginary
root spaces lie in the complex span of the polar space. The result is a
Lie algebra calculation explaining why the compact walls in this locus
allow local control of conjugators.

For an elliptic Cartan, the difference between a Cartan vector and its
image under the Cartan involution is split central. Consequently the
complex-linear involution preserves each root space. If it moves a root
vector, their difference spans the root line by one-dimensionality and
belongs to the complexified polar space. All roots are imaginary, so this
would be a noncompact imaginary root. Neither sign of such a root can
have character value one by the hypothesis and inversion of opposite
root characters.

The coordinate argument of `RealCartanRankOneFixed` applies in a Cartan
weight basis. In a fixed vector, every nonzero coordinate has diagonal
eigenvalue one. Its real part belongs to the real Cartan for weight zero,
and to the compact Lie algebra for nonzero weight by the preceding argument.
For a vector in the Lie algebra of the norm-one group, this puts its Cartan
summand in the same Lie algebra, hence in the compact part by ellipticity.
The intersection with the polar space is zero.
