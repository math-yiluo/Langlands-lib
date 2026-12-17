# Injectivity on framed classes under extension of coefficients

`Langlands.GroupScheme.Loop.grassmannianInjective` proves
`GrassmannianInjectiveStatement`. For an affine flat group scheme locally
of finite presentation over \(k[[t]]\), every injective map \(A\to B\)
of commutative \(k\)-algebras induces an injection on framed torsor
classes. The coefficient map need not be flat.

This separation result uses the description of the affine Grassmannian
by torsors trivialized on the punctured disc in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.1, p. 39. There the test schemes are affine
and Noetherian. Here [Framed](Framed.md) uses a single disc and allows
arbitrary coefficient algebras.

Take representatives with torsors \(P,Q\) over \(A[[t]]\).
`Twist.representable` represents families of equivariant maps from \(P\)
to \(Q\) by a scheme \(Z\). By `Twist.cartesian` its pullback to \(P\)
is the pullback of \(Q\). Thus `affine_families` descends affineness
along the fppf cover \(P\). The two punctured frames give a point of
\(Z\) over \(A((t))\) by the diagonal quotient.

Suppose that the framed torsors become isomorphic over \(B[[t]]\).
`section_of_iso` pairs a point of the first torsor with its image under
the isomorphism. Equivariance and diagonal invariance make the quotient
class constant on fibres. `descend_class` descends it along the torsor
by `CocycleTorsor.exists_desc`. On the punctured disc the resulting
section agrees with the class of the frames because the isomorphism
preserves the frames.

For each coordinate on \(Z\), the negative Laurent coefficients over
\(A\) vanish after mapping to \(B\), hence vanish by injectivity.
`extend_coordinates` takes the nonnegative coefficients and checks the
ring laws using \(A[[t]]\hookrightarrow A((t))\). `extend_point` uses
affineness to recover a morphism from the disc to \(Z\). Its composite
with the structure map restricts to the puncture inclusion, so the same
ring injection shows that this composite is the identity
(`puncture_cancel`). The morphism is therefore a section.

By representability,
evaluation at the universal point of \(P\) gives an equivariant map,
which `EquivariantMap.toHom` makes into a torsor isomorphism.
`iso_of_section` checks the frame condition by evaluating the restriction
of the family on the first frame. This proves equality of the original
quotient classes.
