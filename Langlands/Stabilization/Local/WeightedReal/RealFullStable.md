# The real stable integral for the full Levi

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), V.1.4(1), pp. 477–478, define the stable integral by subtracting
terms indexed by the nonidentity elements of
\(Z(\widehat M)^{\Gamma_{\mathbb R}}/Z(\widehat G)^{\Gamma_{\mathbb R}}\).
When \(M=G\) this quotient is trivial. There is no smaller group term.
The invariant integral of V.1.3, pp. 474–475, is evaluation in this case.
In the auxiliary setting of V.1.4, pp. 478–479, the formula becomes
\[
 S^{\tilde G}_{\tilde G}(d\otimes m,f\otimes n)
  =m(n)\,d(\operatorname{stabilize}(f)).
\]

The auxiliary extension and its inverse central character are those of
`RealStable`. The measure and dual measure are taken on the group
downstairs. `realFullStable` evaluates the underlying invariant functional
of a stable distribution and contracts the two lines. `realStabilize` is
the map from the individual orbital quotient to the stable quotient with
the identity on the measure line. `realStableValue` evaluates on that
stable quotient. All distribution spaces here have prescribed semisimple
support \(U\) downstairs, pulled back to the auxiliary space.

`RealFullStableStatement` asserts surjectivity of measured stabilization
and equality of the full-Levi integral with stable evaluation after this
map. At a stable regular evaluation the value is \(m(n)\) times the sum
of the individual orbital integrals over the rational representatives.
As in `ArchIntegrals` for I.2.4, pp. 34–35, each term uses the square root
of the absolute discriminant downstairs and the quotient by the full
stabilizer upstairs.

For the local property of V.1.4(2)–(3), p. 478, stabilization itself gives
a representative. The statement also treats any measured stable test
whose regular evaluations agree with those of this representative near a
closed set of parameters. The parameter is continuous downstairs, smooth
when pulled back upstairs and invariant under the indicated regular
conjugacies. Its inverse image of the closed set must contain the locus
of elements with semisimple part in \(U\). Agreement in this filter gives
the same integral on every measured stable distribution over \(U\).

Given `OrbitRepresentatives` for \(U\), `realForgetStable` includes stable
distributions into the geometric auxiliary space with its dual measure
line. The statement identifies the integral with `realAuxInvariant` on
this image and characterizes the image by annihilation of the kernel of
measured stabilization, with unique preimage. These are full-Levi results
only and use no induction hypothesis.
