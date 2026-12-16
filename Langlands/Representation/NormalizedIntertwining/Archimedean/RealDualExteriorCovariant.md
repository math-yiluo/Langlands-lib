# Central characters for the paired rank-two flag

Write $s$ and $w$ for the exponent and weight of complex character data $d$.
The normalized pair `discretePair d` is $(s+w/2,s-w/2)$. In the paired basis,
let $Q$ be a theta parabolic with upper triangular Lie algebra. The action
specified by `realFlagTrace` for `positiveDiagonal 0 0 d` is scalar, with value
$$
(s+w/2+1/2)Y_{00} + (s-w/2-1/2)Y_{11}.
$$
`RealDualExteriorCovariant` says that whenever a coefficient has this Lie
action, a right adjoint value for the coinduction map has infinitesimal
character `dualExteriorCharacter (discretePair d)`. The statement assumes
the right adjoint data and does not require the coefficient to be a line.

The proof `realDualExteriorCovariant` first computes the central action on a
vector-valued covariant map $f$ from the enveloping algebra. For each scalar
functional on the range, `paired_covariant` applies
`VermaShifted.character_apply_functional` to its composite with $f$ and the
left regular action in paired matrix coordinates. The diagonal entries above
are the normalized coordinates plus $\rho$. The strictly upper matrix unit
acts by zero on the functional. The coordinate comparison in
`RealPairedCharacterCoordinates` identifies the resulting character, and
separation by the algebraic dual gives $f(z)=\chi(z) f(1)$ for central $z$.

Apply this computation to $f(u)=\varepsilon(u x)$ for the adjunction counit
and each vector $x$ in the right adjoint value. The central endomorphism
intertwines by `center_intertwines_of_restricted_adjoint` and inner type of
the real general linear group. It agrees with the scalar endomorphism after
composition with the counit. Uniqueness in the adjunction then gives equality,
as in `thetaParabolicCoinductionCharacter`.
