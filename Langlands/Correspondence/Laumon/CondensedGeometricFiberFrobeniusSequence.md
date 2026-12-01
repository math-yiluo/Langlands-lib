# The Frobenius sequence of geometric-fibre pushforward on constructible sheaves

Module `Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequence`, namespace
`Langlands.Henniart.Laumon`. This module states
`CondensedGeometricFiberFrobeniusSequenceStatement` and does not prove it.

## Setting

Fix a finite field \(k\), a prime \(\ell \ne \operatorname{char} k\), and an object `X` of
`Over (Spec k)` whose structure morphism is locally of finite type, quasi-compact and separated.
Write \(X_0\) for `X.left` and \(\Lambda\) for `Profinite.padicAlgClRingObj ℓ`, the condensed ring
of \(\overline{\mathbb Q}_\ell\). Let \(p : \overline X \to X_0\) be the projection of the
geometric fibre (`X.hom.geometricFiberProj`), and \(\mathrm{Fr}\) the geometric Galois Frobenius
automorphism of \(\overline X\). On condensed \(\Lambda\)-modules on the pro-étale sites,
\(p^*\) (`upperStar Λ p`) is left adjoint to \(p_*\) (`lowerStar Λ p`), with the adjunction
`upperStarLowerStarAdjunction Λ p`.

Condensed geometric-fibre descent
\(J_0 = \texttt{geometricFiberWeilLowerStar}\ \Lambda\ \texttt{X.hom}\) (weil-conjectures,
`WeilConjectures/WeilSheaf/CondensedModelWeil.lean`) sends a module \(M\) on \(X_0\) to the pair
\((p^* M, e_M)\), where
\(e = \texttt{geometricFiberProjLowerStarFrobeniusIso}\ \Lambda\ \texttt{X.hom}\) is the
isomorphism \((\mathrm{Fr}^{-1})_* \circ p^* \cong p^*\) coming from \(p \circ \mathrm{Fr} = p\).
Its right adjoint is
\(G_0 = \texttt{geometricFiberWeilLowerStarRightAdjoint}\ \Lambda\ \texttt{X.hom}\)
(`Langlands.Correspondence.Laumon.GeometricFiberWeilRightAdjoint`), with adjunction
`geometricFiberWeilLowerStarAdjunction Λ X.hom`.

The Frobenius automorphism of \(p_* p^* M\) is
\[
  \psi_M = \texttt{IsoAlgebra.transportAut}\ e\ (\texttt{upperStarLowerStarAdjunction}\ \Lambda\ p)\ (J_0 M),
\]
the automorphism of \(p_* p^* M\) obtained from \(e_M\) by transport along \(p_*\)
(`Langlands.CategoryTheory.IsoAlgebraInvariantsAcyclic`). By definition, \(G_0(J_0 M)\) is the
equalizer of \(\psi_M\) and the identity, and the unit of the adjunction at \(M\) is a morphism
\(M \to G_0(J_0 M)\) into these invariants.

## The statement

`CondensedGeometricFiberFrobeniusSequenceStatement` asserts the following, for all \(k\),
\(\ell\), `X` as above. Let `M` be a module object of
`Mod (Sheaf (Scheme.ProEt.topology X.left) Ab) (condensedRingObj Λ X.left)` that is
constructible: weil-conjectures' `IsConstructibleModuleObject`
(`WeilConjectures/ConstructibleSheaf/ProEtaleModule/Def.lean`) asks that it be pro-étale locally
finitely presented on the strata of a finite stratification of \(X_0\) by constructible locally
closed subsets. Then:

1. the unit \(M \to G_0(J_0 M)\) of `geometricFiberWeilLowerStarAdjunction Λ X.hom` is an
   isomorphism, expressed as
   `Langlands.Adjunction.unitIsoLocus (geometricFiberWeilLowerStarAdjunction Λ X.hom) M`
   (`Langlands.CategoryTheory.TriangulatedAdjunctionUnitIso`);
2. \(\psi_M - 1\) is an epimorphism, expressed as
   `IsoAlgebra.TransportAutSubIdEpi e (upperStarLowerStarAdjunction Λ p) (J₀ M)`;
3. \(p^* M\) is acyclic for \(p_*\):
   `(lowerStar Λ p).rightAcyclic ((upperStar Λ p).obj M)`. This is weil-conjectures'
   `Functor.rightAcyclic` (`WeilConjectures/CategoryTheory/Abelian/RightDerived/Acyclic.lean`),
   meaning \(R^q p_*(p^* M) = 0\) for every \(q > 0\), for the classical right derived functors
   computed with injective resolutions.

Items 1 and 2 together say that the sequence
\[
  0 \to M \to p_* p^* M \xrightarrow{\ \psi_M - 1\ } p_* p^* M \to 0
\]
is exact, where the first map is the unit \(M \to G_0(J_0 M)\) followed by the inclusion of the
invariants into \(p_* p^* M\).

## Mathematical origin

The morphism \(p\) is a pro-étale torsor under \(\mathrm{Gal}(\bar k / k) \cong
\widehat{\mathbb Z}\), with \(\mathrm{Fr}\) acting as a topological generator. The statement is
a sheaf-level form of the computation of cohomology on \(X_0\) by the continuous cohomology of
\(\widehat{\mathbb Z}\) in Beilinson, Bernstein and Deligne, *Faisceaux pervers*,
(5.1.2.3)–(5.1.2.4), printed pp. 123–124: the continuous cohomology of
\(\widehat{\mathbb Z}\) vanishes outside degrees \(0\) and \(1\), where it is given by the
invariants and the coinvariants of the generator.

Heuristically, \(p_* p^* M\) is the sheaf of continuous functions on \(\widehat{\mathbb Z}\) with
values in \(M\), and \(\psi_M\) is translation by the generator. Then

- the invariants of \(\psi_M\) are the constant functions, which is item 1;
- item 2 says that every continuous function is \(\psi_M f - f\) for some \(f\). This uses the
  \(\ell\)-adic nature of the coefficients. For continuous functions
  \(\widehat{\mathbb Z} \to \mathbb Z/\ell^n\) the cokernel of \(\psi - 1\) is zero, and the
  same is expected for \(\mathbb Z_\ell\) and \(\overline{\mathbb Q}_\ell\). For the discrete
  coefficients \(\mathbb Z\), the cokernel of \(\psi - 1\) on locally constant functions
  \(\widehat{\mathbb Z} \to \mathbb Z\) is \(\mathbb Q\);
- item 3 is the vanishing of the higher direct images along the pro-étale
  \(\widehat{\mathbb Z}\)-torsor \(p\) of a pulled-back constructible sheaf.

This description motivates the statement; this module neither formalizes it nor proves any of
the items. The module
`Langlands.Correspondence.Laumon.CondensedGeometricFiberSheafAcyclicOfFrobeniusSequence` proves
that the statement implies `CondensedGeometricFiberSheafAcyclicStatement`
(`Langlands.Correspondence.Laumon.CondensedGeometricFiberSheafAcyclic`).

## Lean form

Like `Langlands.Correspondence.Laumon.CondensedGeometricFiberSheafAcyclic`, the module removes
the instances `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived` from instance search. Items 1 and 2
are stated with the predicates `Langlands.Adjunction.unitIsoLocus` and
`Langlands.IsoAlgebra.TransportAutSubIdEpi`. By definition, these are `IsIso` of the component
of the unit and `Epi (IsoAlgebra.transportAut e adj (J₀ M) - 𝟙 _)`. Because they are regular
definitions, the kernel compares their arguments directly when another module applies the
statement. Matching the unfolded `IsIso` or `Epi` terms there would instead compare two
elaborations of the same categorical data, which differ in their proof arguments.

The declarations of weil-conjectures used here are those of commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`.
