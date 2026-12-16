# Coefficient functions on geometric fibres of condensed modules

Fix a prime \(\ell\) and a scheme \(X\) whose underlying topological
space is Noetherian. Use the condensed \(\overline{\mathbf Q}_\ell\)
coefficient object `coeff ℓ X` on the small pro-étale site of \(X\).
Write \(F_x\) for `CondensedQbarGeometricEvaluation.fiber ℓ X x`,
the geometric inverse image followed by evaluation over the
algebraic closure of the residue field.

Consider a continuous function \(a:X\to\overline{\mathbf Q}_\ell\)
whose image is contained in a finite extension of \(\mathbf Q_\ell\)
inside \(\overline{\mathbf Q}_\ell\). The endomorphism
`condensedQbarScalar` of the regular module determines a global
coefficient section by evaluation at the unit. Multiplication by
this section on each internal module defines the natural transformation
`coefficientFunctionAction`.

`CondensedQbarFiberScalarsStatement` asserts that this action on
\(F_x(M)\) equals \(a(x)\,\mathrm{id}\) for every internal module \(M\).
It also asserts that every natural transformation \(F_x\to F_y\)
after forgetting the vector space structure to abelian groups lifts
uniquely to a natural transformation of vector space valued functors.
The domain of all these functors is the full category of internal
modules. Constant functions supply the action of every scalar.

The first assertion extends the regular-module computation in
`condensedQbar_canonical_coefficient_properties`. The second is a
linearity criterion for the geometric specialization used in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Lemma 7.7.5 (p. 130).
It does not assert existence of a specialization with any prescribed
compatibility with pairings.
