# Proof of upper triangular Bruhat recovery for `GL_N`

`generalLinearUpperBruhatRecovery` proves
`GeneralLinearUpperBruhatRecoveryStatement` by applying the rational
Bruhat covering to the general linear group scheme with its diagonal
maximal split torus. The cocharacter with weights \(-j\) in coordinate
\(j\) is generic because its weights are pairwise distinct. In rank zero,
the weight function has empty domain, so the same argument applies.

The dynamic parabolic for this cocharacter is the block parabolic with
strictly decreasing weights. Its rational points are upper triangular
under `GeneralLinear.rationalPointsEquiv`. In the general Bruhat
factorization the middle point belongs to the normalizer of the diagonal
torus. Its Weyl action agrees with that of a permutation point. The
middle point times the inverse permutation point centralizes the
diagonal torus, so it lies in the dynamic parabolic and can be absorbed
into the first factor. The rational point equivalence carries the
permutation point to the concrete `GeneralLinear.permutation` matrix.

This specializes the covering in Borel and Tits, *Groupes réductifs*
(1965), §5.15, printed p. 100, to the concrete factorization statement.
