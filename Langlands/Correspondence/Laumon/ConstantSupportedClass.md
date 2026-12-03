# Supported pullback with coefficients from the field

Let \(T\) belong to the bounded constructible category of
\(\overline{\mathbf Q}_\ell\)-complexes on \(\operatorname{Spec} k\), with
\(k\) of prime characteristic different from \(\ell\). For a map of
separated finite-type \(k\)-schemes, `upperStarFromPointIso` identifies the
pullback of the coefficient induced by \(T\) with the coefficient induced by
\(T\) on the source. It uses the pullback composition isomorphism and
commutativity with the structure maps. Associativity of pullback composition
proves `upperStarFromPointIso_paste`.

`supportedClassPullbackFromPoint` is the additive supported pullback followed
by this coefficient comparison. Horizontal pasting for supported pullback and
the coefficient comparison give a composition law in which the source and
target coefficients are already expressed as pullbacks of \(T\). The identity
case follows from the composition law and injectivity, since ordinary
pullback by an identity is faithful. These formulas apply to any fixed
complex \(T\).
