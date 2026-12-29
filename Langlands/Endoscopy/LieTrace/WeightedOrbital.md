# Regular weighted orbital integrals

Waldspurger, *Une formule des traces locale pour les algèbres de Lie
p-adiques* (1995), III.1, p. 48 defines the weighted orbital integral
when the centralizers in the Levi and the ambient group agree. Here
\(X\) is regular semisimple in the ambient Lie algebra and
`StabilizerInLevi A X` says that the full rational stabilizer \(T=G_X\)
lies in the image of the Levi chart. With \(d\dot g\) the quotient
measure specified by `LieKernel.Measures`, `weightedJ` is
\[
 J_M^G(X,f)=|D^G(X)|_F^{1/2}
   \int_{T\backslash G} f(\operatorname{Ad}(g^{-1})X)v_M(g)\,d\dot g .
\]
The discriminant factor and the orbit map are the ones in `LieKernel.Kernel.J`.
This definition is restricted to regular elements. It does not define the
singular limit of III.2.

`quotientOne` and `quotientTwo` evaluate `arthurOne` and `arthurTwo`
at chosen representatives. `WeightedOrbitalStatement` asserts their
agreement with the group weights on every representative under the
stabilizer condition, as well as continuity. It asserts absolute
integrability of the single integrand and of
\[
 f(\operatorname{Ad}(g^{-1})X) f'(\operatorname{Ad}(h^{-1})X)
 v_M(g,h)
\]
on \((T\backslash G)^2\) for the product quotient measure. The single
integral with its discriminant factor defines a complex linear form
which vanishes on tests vanishing on the orbit.

The second weight comes from V.1, p. 61. There the double integral for
an element elliptic in \(M\) is written on \((A_M\backslash G)^2\).
In that case \(A_T=A_M\) and the torus normalization in I.4, p. 45,
gives \(T/A_M\) total mass one. With arbitrary Haar measures a comparison
of those two integrals must account for the volume in each variable.
The integrability assertion here is on the centralizer quotient alone.
For a fixed regular \(X\), the orbit is closed and the orbital test
pullbacks have compact support on that quotient. Continuity of the
weights then suffices for both integrals.
