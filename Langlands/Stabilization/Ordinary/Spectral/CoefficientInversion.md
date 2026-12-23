# Inversion of the principal coefficient equations

Arthur, *A stable trace formula I*, §5, pp. 77–79, (5.6)–(5.8), gives the
change of spectral basis and its inverse. Section 7, pp. 97–100, uses inverse
support from ordinary discrete characters, then forward support from the
endoscopic set. The restricted matrix can therefore be rectangular. This
module identifies the part of the inversion needed for (7.9)–(7.10) on
character coordinates at one infinitesimal parameter.

`StableFamily.column` evaluates the ordinary coordinates on a lift of one
endoscopic coordinate. Evaluating `delta_expansion` on this test gives
`right_inverse` for every pair of endoscopic indices. `inverse_expansion`
uses the inverse kernel condition only for rows from the ordinary support.
Evaluating on ordinary single tests gives `left_inverse` for these rows
against all enlarged columns. Both identities use ordinary complex products.
The proof does not assert the left inverse identity on the additional rows or
identify an arbitrary lift there with the canonical adelic inverse factors.

`principal_unique` associates to any proposed coefficient vector the linear
form obtained by pairing it with the finitely supported endoscopic values of
each test. This form and the recursive subtraction kill the common ordinary
kernel. The principal equations force equality on each ordinary single test,
so `CharacterCoordinates.ext_iff` gives equality on all tests. Evaluating on
endoscopic single tests proves uniqueness, without commuting infinite sums.

`Lower.principal_iff` inserts the proper weighted sum over stable indices at
lower rank into `PrincipalEquations`. Its unique solution is the coefficient
of the recursive subtraction. Existence uses the lower expansion and support
and the individual character kernel hypotheses. Neither the current
quasisplit support statement of *A stable trace formula III*, §9, p. 132,
nor its comparison on unstable tests is needed for this uniqueness step.
The character and transfer hypotheses themselves are separate obligations.
