# The linear elliptic character norm on torus quotients

`kpLinearEllipticNorm` proves `KPLinearEllipticNormStatement`. Let $F$ be a nonarchimedean local field of characteristic zero, $r>0$, and $\pi$ an irreducible representation of $G=\mathrm{GL}_r(F)$ square-integrable modulo the center. Let $\Theta$ give its character values at regular elliptic elements. For a representative set of rational Weyl tori, equip each quotient $Q_T=T/(T\cap Z(G))$ with any Borel Haar measure $\mu_T$.

There are integrable functions $a_T$ on the quotients for the elliptic members of this set, satisfying at regular points
$$
a_T([t])=\frac{|D(t)|_F}{|W_F(T)|}|\Theta(t)|^2.
$$
Their normalized integrals satisfy
$$
\sum_{T\text{ elliptic}}\mu_T(Q_T)^{-1}\int_{Q_T}a_T\,d\mu_T=1.
$$

## Derivation

Use `exists_kpSteinbergKernelData` and `nonempty_kpLocalSplitData` for covering degree one and determinant parameter zero. The projection is a topological group isomorphism by `orderOneCoverEquiv`. Pull back the representation, its square-integrability modulo the center, irreducibility, and its elliptic character values. Genuineness is automatic since the coefficient group is trivial.

Restrict the projection to each torus preimage. This isomorphism identifies the intersections with the respective ambient centers, so it induces an isomorphism on their quotients. Push each ordinary quotient Haar measure to the covering quotient by the inverse isomorphism. Use `kpEllipticOrthogonality` with the pulled-back representation in both slots. Injectivity of the projection makes all lifts good. Pulling back the descended products therefore gives the stated values on regular points. The change of variables preserves both the integrals and the total volumes, and the diagonal pairing equals one.
