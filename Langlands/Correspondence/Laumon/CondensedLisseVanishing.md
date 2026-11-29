# Vanishing of degree-zero compact cohomology of a locally free module

Throughout, \(\ell\) is a prime and \(\Lambda_X\) denotes the condensed
coefficient ring of \(\overline{\mathbf Q}_\ell\) on the pro-étale site of a
scheme \(X\), written `condensedRingObj (Profinite.padicAlgClRingObj ℓ) X`.
Module objects over \(\Lambda_X\) in abelian sheaves are equivalent to sheaves
of modules over the constant \(\ell\)-adic sheaf by the equivalence
`adicSheafEquivCondensedMod` of the dependency `weil-conjectures`. The four
statements of this module are in the namespace `AlgebraicGeometry.ProEtale`.

**Lisse sheaves.** Let \(M\) be a module object over \(\Lambda_X\) that is
locally free in the sense of `IsLocallyFree`: there is a pro-étale cover of
\(X\) on whose members the pullback of \(M\) is free of finite rank. Then the
\(\ell\)-adic sheaf corresponding to \(M\) is lisse. This is
`isAdicLisseSheaf_inverse_obj_of_isLocallyFree`. On each member of the cover
the equivalence commutes with pullback
(`adicUpperStarCompCondensedModIso`), so the pullback of the
\(\ell\)-adic sheaf corresponds to a free module of finite rank, which is
lisse by `isAdicLisseSheaf_inverse_obj_finiteFree`; being lisse is local for
pro-étale covers (`IsAdicLisseSheaf.of_presieve`). The converse implication is
`IsAdicLisseSheaf.isLocallyFree` of the dependency.

**Sections of an extension by zero.** Let \(i\colon U\to Z\) be an open
immersion of schemes and \(N\) a locally free module object over
\(\Lambda_U\). Assume the following condition on points: for every point
\(y\) of \(U\) there is a point \(y'\) of \(U\) specializing to \(y\) and a
point \(x\) of \(Z\) outside the image of \(i\) such that \(i(y')\)
specializes to \(x\). Then every morphism from the regular module
\(\Lambda_Z\) to the extension by zero \(i_!N\) is zero. This is
`eq_zero_of_regular_hom_openImmersionLowerShriek`. The proof transports the
morphism through the equivalence, which commutes with extension by zero
(`adicOpenImmersionLowerShriekCompCondensedModIso`) and sends the constant
sheaf to the regular module (`adicSheafEquivCondensedModUnitIso`). The
resulting global section of the extension by zero of a lisse sheaf vanishes
by `eq_zero_of_forall_specializes_notMem_range`, applied to the identity of
\(U\): the section is zero near each point outside \(U\), and a section of
a lisse sheaf that vanishes near a specialization of a generization of every
point is zero.

**The derived pushforward.** Let \(\Lambda\) be any commutative condensed
ring, \(g\colon Z\to S\) a morphism of schemes and \(P\) a module object over
\(\Lambda_Z\) such that every morphism \(\Lambda_Z\to P\) is zero. Then every
morphism in the derived category from \(\Lambda_S\) in degree zero to
\(Rg_*\) of \(P\) in degree zero is zero. This is
`CondensedRing.eq_zero_of_single_regular_hom_rightDerivedLowerStar`. By the
derived adjunction `derivedUpperStarLowerStarAdjunction` such a morphism
corresponds to a morphism from \(Lg^*\Lambda_S\), which is \(\Lambda_Z\) in
degree zero because pullback is exact and preserves the regular module, to
\(P\) in degree zero. The embedding of modules in degree zero is fully
faithful, so the morphism comes from a morphism \(\Lambda_Z\to P\).

**Compact cohomology.** Let \(f\colon U\to S\) be a morphism with a
compactification \(c\), an open immersion \(i\colon U\to Z\) followed by a
proper morphism \(g\colon Z\to S\). Let \(N\) be a locally free module object
over \(\Lambda_U\), and assume the condition on points above for \(i\). Then
every morphism from \(\Lambda_S\) in degree zero to
\(Rg_*\,i_!N\), the compact pushforward
`rightDerivedLowerShriekOfCompactification` of \(N\) in degree zero for the
compactification \(c\), is zero. This is
`eq_zero_of_single_regular_hom_rightDerivedLowerShriek`; it combines the two
preceding statements, since extension by zero is exact and so commutes
with the embedding of modules in degree zero. When \(S\) is the spectrum of a
field, the statement says that there is no nonzero morphism from the unit to
the compact cohomology complex of \(N\). The only hypothesis on \(U\) is the
condition on points.

The condition on points holds when \(U\) is irreducible and its image is not
closed in \(Z\): every point is a specialization of the generic point, whose
closure in \(Z\) meets the complement. This module does not prove that
criterion; the dependency has `AlgebraicGeometry.exists_specializes_notMem_range`
for it.

The statement for compact cohomology is the vanishing of
\(H^0_c\) of a lisse sheaf on a nonproper curve, which Laumon 1987,
Proposition (1.4.3.2)(i), p. 150, uses for the Kummer and Artin–Schreier
tensor product on the punctured line over an algebraic closure. The module
proves the general statement above and does not specialize it to that sheaf.
