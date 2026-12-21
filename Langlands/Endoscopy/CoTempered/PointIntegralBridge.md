# A compact numerator on the line from the point group

`MainDiagram.PointIntegralBridgeStatement` concerns one same-Levi integral, from
`Y.D` to the pullback of `Y.D` by the representative `w.rep`. Write \(X\) for
the ambient group of the series, \(K_0\) for its compact subgroup and \(N,N'\)
for these two radicals. The integration space is `WeylQuotient N N' 1` and the
measure is `vol`. For the maximal reflection one takes `w = titsLift Y.D ls ε hw`.

## Point presentation

`PointPresentation` requires the following data to exist.

* Over a nonarchimedean local field take a connected reductive group and its
  group \(H\) of rational points with the canonical topology. Use the structural
  data of `Plancherel.ConditionalParabolicIntertwiningStatement`, including the
  two common-Levi root presentations, their geometric radicals, the represented
  auxiliary opposite and its radical, a finite Weyl enumeration, the point
  decompositions, closedness and continuous projections, both factorizations by
  the same compact open \(K\), and a compatible quotient measure `qν` for the
  indicated regular left and right Haar measures. The inducing representation
  \(\pi\) on the literal point Levi is smooth, admissible and of finite length.
* The characters \(\chi_s\) are unramified for the full rational norm family and
  satisfy \(\chi_s(m)=\exp(s b_m)\) with real \(b_m\). For \(\Re s\ge0\) the
  pairing of their normalized real part with every relative root positive for
  the first presentation and negative for the second is at least \(c\Re s\),
  with one \(c>0\). The pairing uses `weylInducedCharacterForm`. This records
  the direction of the determinant twist. Convergence and rationality are
  absent from this root inequality.
* `PointRestriction` gives a homomorphism \(j:H\to X\) taking \(K\) into
  \(K_0\), a fixed linear equivalence of inducing carriers, and restriction
  of each normalized section along \(j\) with that identification of values.
  Each smooth dual test on the ambient Levi pulls back to a smooth dual test
  for \(\pi\otimes\chi_s\). The map of quotients **from** the ambient integral
  **to** the point integral carries `vol` to `qν`. For each \(y\in N'\) it
  carries its class to the class of a point radical element \(u\) with
  \(j(u)=y\).

For a full even orthogonal group this formulation allows restriction to the
special orthogonal group, with the induction on the entire restricted carrier.
The representative and the arguments of the ambient sections may lie outside
that subgroup. The statement requires the presentation, including the
restriction data and root inequality, in each application. It does not construct
classical group schemes or the presentation from a group label.

## Conclusion and origin

`PointIntegral` gives a real threshold \(C\), an entire scalar \(d\) nonzero
for \(\Re s>C\), and linear maps \(L_s\) from the fixed compact source picture
to the ambient inducing space. Every algebraic dual evaluation of \(L_s f\)
is entire for fixed compact \(f\). For every ambient section \(f_s\) on that
half-plane, the convergent same-Levi integral at 1 has value
\(d(s)^{-1}L_s(f_s|_{K_0})\). This includes absolute convergence against
all smooth dual tests. The choice of \(d\) precedes every input and test.

This is a derived restriction of J.-L. Waldspurger, *La formule de Plancherel
pour les groupes p-adiques*, IV.1, printed pp. 277–278, definition of rational
operators and Théorème IV.1.1 (`waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`). The
one denominator there is nonzero throughout the convergence region. The root
bound places a right half-plane inside it. Restriction to compact arguments
makes the input independent of the parameter and evaluation at 1 reads off
the desired numerator. The same-Levi integral is the one before left
translation in AGIKMS, arXiv:2410.13504v3, §A.6, p. 151, applied to the
reflection in Theorem 6.5.1, Steps 3–4, pp. 115–117
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
