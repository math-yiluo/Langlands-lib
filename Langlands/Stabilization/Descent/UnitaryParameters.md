# The ordinary parameter at the degree-four unitary identity

`UnitaryParametersStatement` specializes the ordinary construction of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2 (2016), VII.1.1–2, pp. 749–756, to `UnitaryOrbit.Chart`. The
matrices and the example are internal to `UnitaryChart`. They describe
the special unitary group for the form with diagonal (1,1,1,−1) and the
twist specified there. `unitaryPoint C` is the rational identity with
quasi-semisimplicity supplied by `C.ss`. Its ellipticity is `C.elliptic`.

In this chart the change of basis `g C.a` is realized by a geometric
transporter x. For every such x, `C.q x` has matrix d with diagonal
(1,−1,1,−1). This uses the transporter calculation of
`UnitaryTransportStatement` and injectivity of the chart. Even this
torus endpoint cannot be special by `C.missed`.

For any frame A containing the endpoint in its torus, the statement
requires a unique positive parameter satisfying `Readout` at x. To test a
particular parameter one supplies its represented torus class and the
lifts preserving the induced Borel and differing from the translated
cochain by a connected correction. The conclusion identifies its quotient
class with `chiOrd` at the identity and gives `BasedAction` there.

Specifically, the modified **linear** action ω(σ)σ on the torus sends μ
to the class represented by `C.D.z σ * C.q x`. The matrix is
`shift C.a σ • d` by the central scalar formula of `UnitaryTransportStatement`.
This is the positive power of the translation in VII.1.2, p. 752,
obtained when the inverse translation of the origin is moved to the other
side of the fixed-point equation. The formula describes a representative
before passing to coinvariants. The statement is uniform in the given
chart and frame. It leaves construction of a diagonal frame and explicit
Weyl lifts separate.
