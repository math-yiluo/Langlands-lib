# Right translation of modular functions in compact coordinates

Let \(G\) be a second countable locally compact Hausdorff group with
two-sided Haar measure and a product homeomorphism \(P\times K\to G\),
where \(P\) is closed and \(K\) is compact. In
`CompactFactorizationRightTranslationStatement`, integration over \(K\)
against Haar measure is invariant under ambient right translation for
nonnegative measurable functions \(\varphi\) that satisfy
\(\varphi(p y)=\Delta_P(p)\varphi(y)\).

The proof uses Haar factorization in `CompactFactorizationHaar`. Choose a
compact neighborhood \(W\) in \(P\), and define \(f(pk)=1_W(p)\varphi(k)\).
Integration of \(f(py)\) in \(p\) against left Haar measure gives the mass
of \(W\) times \(\varphi(y)\). This follows from the factorization of \(y\)
and the right translation formula for left Haar measure on \(P\).
Integrating \(f(y g)\) and \(f(y)\) in the product coordinates and using right
invariance of Haar measure on \(G\) yields the claimed identity after
cancelling the two positive finite constants.

This is the compact integral used in the compact realization of normalized
induction. It also underlies the diagonal coefficient formula for spherical
functions in Knapp, *Representation Theory of Semisimple Groups* (1986),
§VII.8, (7.40)–(7.41), printed pp. 185–186.
