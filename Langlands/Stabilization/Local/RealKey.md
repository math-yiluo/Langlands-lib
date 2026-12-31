# The first key hypothesis on a real transfer chart

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.3.5, p. 1164, (1) and key hypothesis 1, transfer the epsilon
function and the constant term to the same auxiliary point. In X.7.7,
pp. 1237–1239, they reduce proportionality to a kernel implication on
a dense set. `RealKey.Statement` gives this implication from density
to a smooth multiplier for one archimedean chart. It uses all tests
in the ambient quotient `B.C.Q`.

## Transfer convention

`Data` fixes a component of the real system and identifies its Levi
with the real chart \(X\). The ambient group is the top Levi of this
component's integral node. A `LeviChart` relates the two twisted
spaces and the character on \(X\) is the restricted character. For
every representative of the ambient component test, `normalized`
requires a representative of its constant term given pointwise by
`LeviChart.constantTerm`. This uses the integral over the radical
and compact subgroup with the two fixed Haar measures, the character
and the square root of the modulus.

For every matching representative \(a\) used in a transfer, the
component coordinate of `L.point a` must be `realSourceForm` at \(a\),
with zero coordinates on the other components. The point must lie in
`L.regular` and admit a decomposition under the system's transfer map.
Assume the compact and invariant links and orbital density of
`RealInsertion`, together with its named comparison, link, regrouping
and quotient inputs. The first conclusion, using the links of vol. 2,
IX.7.4, p. 1108 and IX.8.3, pp. 1116–1117, identifies the epsilon
evaluation at **each** such representative with the endoscopic
invariant weighted integral minus the ordinary invariant weighted
integral for every such decomposition.

The auxiliary stable system is `GeometricTransfer.RealStable`. For its
norm chart we require compatible measures, a factor satisfying both
transformation laws and representatives of every rational matching
fibre. Write \(d\) for the absolute pinned determinant. The transfer
row on an almost compact class \(q\) is
\[
 A_p(q)=\sum_{a\in R_p}
 d\,\Delta(p,a)\sqrt{D_a/d}\,O_a(q),
\]
where \(\Delta\) is the extended factor without discriminants and
\(O_a\) is the full-centralizer integral specified by
`RealInsertion.Computes`. This is the full-centralizer expression of
`GeometricTransfer.ArchIntegrals` in `ArchMatching`, following vol. 1,
I.2.4, pp. 34–35. In these coordinates the inverse centralizer index
in the connected-centralizer convention has already been absorbed.
The two linear forms \(C_p,E_p\) are its composites with the included
normalized constant term and the epsilon insertion, respectively.

## Regularity and conclusion

The domain downstairs is the image of the strongly regular auxiliary
rows. `Regularity` assumes continuity of the two families on auxiliary
rows. Stably conjugate projections must admit a central alignment of
the lifts with identical transversals. Locally one can choose a section
along which the two values for each test admit smooth extensions on
the group downstairs. Only the germ of the section at the given point
is relevant. Finally, either some test detects the ordinary row or the
transversals of all lifts are empty over a neighbourhood. These are
explicit hypotheses on the real chart and on the test space.

Assume that the rows where \(\ker C_p\subseteq\ker E_p\) are dense.
Then all two-by-two minors of the two forms vanish everywhere. There
is a unique smooth function \(s\) downstairs, constant on stable
classes, satisfying
\[
 E_p(f)=s(\operatorname{pr}p)\, C_p(f)
\]
and normalized to zero where the entire ordinary form vanishes.
Smoothness means agreement near each point with a function smooth
there on the ambient real Lie group. The density assumption and the
real chart hypotheses are separate from this local conclusion.
