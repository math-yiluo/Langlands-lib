# Transport of geometric compact supports

`CompactConjugacyStatement` is an internal comparison for the varying
finite extension formula after Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Proposition 8.1.13, p. 140. The algebraic closures of
the base field and of a finite extension can be identified by a field
isomorphism extending the inclusion of the base field. This comparison
allows the same geometric cohomology groups to be used in every degree
of extension.

Let \(s:K\simeq L\) be an isomorphism of separably closed fields of
positive characteristic different from the prime \(\ell\).
Let \(X/K\) and \(Y/L\) be separated schemes of finite type and
\(e:Y\simeq X\) a scheme isomorphism above \(\operatorname{Spec}(s)\).
For each integer \(i\) the statement gives a linear isomorphism
\[
t:H^i_c(X,\overline{\mathbf Q}_\ell)
  \simeq H^i_c(Y,\overline{\mathbf Q}_\ell).
\]
One such \(t\) works for every pair of proper endomorphisms \(f\) of
\(X/K\) and \(g\) of \(Y/L\) satisfying \(e\circ g=f\circ e\).
The asserted identity is \(t f^*=g^* t\), with pullbacks defined by
`compactMap`. In particular the two traces agree.

This is the isomorphism case of change of base. The square of structure
maps with horizontal isomorphisms is cartesian. Transport through it
identifies the lower shriek of the constant unit and the proper pullback
maps built from adjunction and the monoidal unit comparison. On the
geometric points the equivalence preserves the shifted unit used by
`gradedHom`, with the same coefficient field `PadicAlgCl ℓ` on both sides.
The statement asks for the resulting intertwining property, without
specifying a choice of linear isomorphism.
