# Frobenius invariants of constructible sheaves on the geometric fibre

Module `Langlands.Correspondence.Laumon.CondensedGeometricFiberSheafAcyclic`, namespace
`Langlands.Henniart.Laumon`. This module states
`CondensedGeometricFiberSheafAcyclicStatement` and does not prove it.

## Setting

Fix a finite field \(k\), a prime \(\ell \ne \operatorname{char} k\), and an object `X` of
`Over (Spec k)` whose structure morphism is locally of finite type, quasi-compact and separated;
write \(X_0\) for `X.left` and \(\Lambda\) for `Profinite.padicAlgClRingObj ℓ`, the condensed ring
of \(\overline{\mathbb Q}_\ell\). Let \(p : \overline X \to X_0\) be the projection of the
geometric fibre and \(\mathrm{Fr}\) the geometric Galois Frobenius automorphism of
\(\overline X\).

Condensed geometric-fibre descent
\(J_0 = \texttt{geometricFiberWeilLowerStar}\ \Lambda\ \texttt{X.hom}\) (weil-conjectures,
`WeilConjectures/WeilSheaf/CondensedModelWeil.lean`) sends a condensed \(\Lambda\)-module \(N\)
on the pro-étale site of \(X_0\) to the pair \((p^* N, \varphi_N)\), where
\(\varphi_N : (\mathrm{Fr}^{-1})_* p^* N \cong p^* N\) comes from \(p \circ \mathrm{Fr} = p\).
Its right adjoint
\(G_0 = \texttt{geometricFiberWeilLowerStarRightAdjoint}\ \Lambda\ \texttt{X.hom}\), with the
adjunction `geometricFiberWeilLowerStarAdjunction Λ X.hom`
(`Langlands.Correspondence.Laumon.GeometricFiberWeilRightAdjoint`), sends a pair
\((M, \varphi)\) to the Frobenius invariants of \(p_* M\): the equalizer of the identity and an
automorphism \(\psi\) of \(p_* M\) obtained from \(\varphi\). In particular \(G_0(J_0 N)\) is the
equalizer of the identity and an automorphism \(\psi_N\) of \(p_* p^* N\), and the unit of the
adjunction at \(N\) is a morphism \(N \to G_0(J_0 N)\) into these invariants.

## The statement

`CondensedGeometricFiberSheafAcyclicStatement` asserts: for all \(k\), \(\ell\), `X` as above and
every module object `M` of `Mod (Sheaf (Scheme.ProEt.topology X.left) Ab) (condensedRingObj Λ X.left)`
that is constructible (weil-conjectures' `IsConstructibleModuleObject`,
`WeilConjectures/ConstructibleSheaf/ProEtaleModule/Def.lean`: pro-étale locally finitely
presented on the strata of a finite stratification of \(X_0\) by constructible locally closed
subsets),

1. the unit \(M \to G_0(J_0 M)\) of `geometricFiberWeilLowerStarAdjunction Λ X.hom` is an
   isomorphism, expressed as `Langlands.Adjunction.unitIsoLocus (geometricFiberWeilLowerStarAdjunction Λ X.hom) M`
   (`Langlands.CategoryTheory.TriangulatedAdjunctionUnitIso`); and
2. \(J_0 M\) is acyclic for \(G_0\):
   `(geometricFiberWeilLowerStarRightAdjoint Λ X.hom).rightAcyclic ((geometricFiberWeilLowerStar Λ X.hom).obj M)`,
   weil-conjectures' `Functor.rightAcyclic`
   (`WeilConjectures/CategoryTheory/Abelian/RightDerived/Acyclic.lean`), meaning
   \(R^q G_0(J_0 M) = 0\) for every \(q > 0\), for the classical right derived functors
   `Functor.rightDerived` computed with injective resolutions in the category of pairs.

## Mathematical origin

The morphism \(p\) is a pro-étale torsor under \(\mathrm{Gal}(\bar k / k) \cong
\widehat{\mathbb Z}\), with \(\mathrm{Fr}\) acting as a topological generator, and the
statement is a sheaf-level form of the computation of cohomology on \(X_0\) by the continuous
cohomology of \(\widehat{\mathbb Z}\) in Beilinson, Bernstein and Deligne, *Faisceaux pervers*,
(5.1.2.3)–(5.1.2.4), printed pp. 123–124: the continuous cohomology of \(\widehat{\mathbb Z}\)
vanishes outside degrees \(0\) and \(1\), where it is given by the invariants and the
coinvariants of the generator.

Heuristically, \(p_* p^* M\) is the sheaf of continuous functions on \(\widehat{\mathbb Z}\) with
values in \(M\), and \(\psi_M\) is translation by the generator. Then

- the invariants of \(\psi_M\) are the constant functions, which is item 1: \(M\) is recovered
  as the Frobenius invariants of \(p_* p^* M\);
- item 2 combines the vanishing of \(R^q p_*\) on \(p^* M\) for \(q > 0\) with the surjectivity
  of \(1 - \psi_M\) on \(p_* p^* M\): the coinvariants of the functions on
  \(\widehat{\mathbb Z}\) vanish. This uses the \(\ell\)-adic nature of the coefficients. For
  continuous functions \(\widehat{\mathbb Z} \to \mathbb Z/\ell^n\) the cokernel of
  \(1 - \psi\) is zero, and the same is expected for \(\mathbb Z_\ell\) and
  \(\overline{\mathbb Q}_\ell\). For the discrete coefficients \(\mathbb Z\), the cokernel of
  \(1 - \psi\) on locally constant functions \(\widehat{\mathbb Z} \to \mathbb Z\) is
  \(\mathbb Q\).

This description motivates the statement; this module neither formalizes it nor proves
either item. The module
`Langlands.Correspondence.Laumon.CondensedGeometricFiberDerivedUnitOfSheafAcyclic` proves that
the statement implies `CondensedGeometricFiberDerivedUnitStatement`
(`Langlands.Correspondence.Laumon.CondensedGeometricFiberDerivedUnit`), and hence full
faithfulness of Weil realization.

## Lean form

Like `Langlands.Correspondence.Laumon.CondensedGeometricFiberDerivedUnit`, the module removes the
instances `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived` from instance search. The unit
condition is stated with the predicate `Langlands.Adjunction.unitIsoLocus` rather than directly
as `IsIso` of the component of the unit; the two are equivalent by definition
(`Langlands.Adjunction.unitIsoLocus_iff`).

The declarations of weil-conjectures used here are those of commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`.
