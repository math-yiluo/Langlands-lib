# Constant terms and sharp characters

`SharpConstant.sharpConstant` proves `SharpConstant.Statement` over a
nonarchimedean local field of characteristic zero. This is the local
calculation at the separating places in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.7.7,
pp. 1238–1239. The two lifting properties used below are hypotheses
motivated by the maps from \(M_\flat\) in X.7.4, p. 1234.

Fix `DescentLaws` and two systems satisfying `Aligned`. Write \(C\)
for `L.constant laws` and \(T_e\) for `W.entry e`.
Given a character \(\xi\) agreeing with \(\chi\) on common lifts
(`Extends`), the projection satisfies
\[
 T_e(C(f^\xi)) = \mathbf{1}_{\omega_{\sharp,e}=\chi}\, T_e(Cf).
\]

First compare the two constant terms on a common strongly regular orbit.
`SourceLevi.eval` expresses the Levi value as the ambient normalized
value. The two transformation rules in `Aligned` replace the orbit by
the same new one and give the same measure factor. Applying
`SourceLevi.eval` again and separating the classes by
`SourceRestriction.eq_of_eval` with `laws.separation` proves
\(C(a f)=b(Cf)\) whenever `Related L a b` holds. This step requires
neither lifting property.

Apply the hypothesis `SharpProjectionStatement` in both systems.
The average of X.6.1(i), pp. 1220–1221, for \(\omega=1\) uses the
character itself as weight. Here the local extension convention of
X.6.3, p. 1223, allows \(\xi\) extending \(\omega\). The ambient
projection has eigencharacter \(\xi^{-1}\).
Transfer of a translated Levi test at \(e\) multiplies the component by
\(\omega_{\sharp,e}^{-1}\).

For a matching character choose representatives of the ambient finite
quotient admitting common lifts. The projection is independent of that
choice. Each summand of its unnormalized average has the original
transfer after taking the constant term. Indeed, equivariance gives the
Levi action. For a chosen representative \(a\) paired with \(b\) the
scalar is
\[
 \xi(a)\,\omega_{\sharp,e}(b)^{-1} = \chi(b)\,\chi(b)^{-1}=1.
\]
Division by the nonzero quotient order then gives the original
component.

For a different character, suppose the projected component is nonzero.
Lift any Levi sharp point to a related pair. The two action laws and
equivariance give two scalar multiples of this nonzero vector that are
equal. Cancelling the vector and inverting the two scalars identifies
the characters on the given Levi sharp point. This contradicts their
inequality since the Levi sharp point was arbitrary.

Finally, for each auxiliary row \(p\), `System.Reads` supplies one
regular evaluation that recovers `auxiliaryValue B p` from \(T_e\)
for every Levi class. Apply it to the component identity and use
linearity to send the zero component to zero. This uses the exact
row equality in `Reads`, with the reciprocal rational component
index in `auxiliaryValue` and no additional `twistRoot` factor.
