# Full faithfulness of Weil realization on bounded constructible complexes

Module `Langlands.Correspondence.Laumon.WeilRealizationFullyFaithfulProof`, namespace
`Langlands.Henniart.Laumon`.

## The theorem

`weilRealizationFullyFaithful` proves
[WeilRealizationFullyFaithfulStatement](WeilRealizationLifting.md): for every finite field
\(k\), prime \(\ell \ne \operatorname{char} k\) and separated \(k\)-scheme \(X\) of finite type
(an object `X` of `Over (Spec k)` whose structure morphism is locally of finite type,
quasi-compact and separated), the Weil realization

\[ \texttt{weilRealization}\ k\ \ell\ X : D^b_c(X)[\overline{\mathbb Q}_\ell] \longrightarrow
\texttt{WeilComplex}\ k\ \ell\ X \]

is full and faithful. The theorem depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## The proof

Write \(X_0\) for `X.left`, \(\Lambda\) for `Profinite.padicAlgClRingObj ℓ` (the condensed ring
of \(\overline{\mathbb Q}_\ell\)), \(p : \overline X \to X_0\) for the projection of the geometric
fibre, \(J_0\) for condensed geometric-fibre descent `geometricFiberWeilLowerStar Λ X.hom` and
\(G_0\) for its right adjoint `geometricFiberWeilLowerStarRightAdjoint Λ X.hom`. The proof is one
term that composes four results of the Library, from the sheaf level up to complexes.

1. `condensedGeometricFiberFrobeniusSequence`
   ([page](CondensedGeometricFiberFrobeniusSequenceProof.md)) proves
   [CondensedGeometricFiberFrobeniusSequenceStatement](CondensedGeometricFiberFrobeniusSequence.md).
   For every constructible module object \(M\) on the pro-étale site of \(X_0\), it gives three
   things. The unit \(M \to G_0(J_0 M)\) is an isomorphism. \(\psi_M - 1\) is an epimorphism,
   where \(\psi_M\) is the Frobenius automorphism of \(p_* p^* M\). And \(p^* M\) is acyclic for
   \(p_*\).
2. `condensedGeometricFiberSheafAcyclic_of_frobeniusSequence`
   ([page](CondensedGeometricFiberSheafAcyclicOfFrobeniusSequence.md)) turns these into
   [CondensedGeometricFiberSheafAcyclicStatement](CondensedGeometricFiberSheafAcyclic.md): for
   every constructible \(M\), the unit \(M \to G_0(J_0 M)\) is an isomorphism and \(J_0 M\) is
   acyclic for \(G_0\). Acyclicity comes from the last two items of step 1, because \(G_0\) is
   \(p_*\) followed by Frobenius invariants.
3. `condensedGeometricFiberDerivedUnit_of_sheafAcyclic`
   ([page](CondensedGeometricFiberDerivedUnitOfSheafAcyclic.md)) proves
   [CondensedGeometricFiberDerivedUnitStatement](CondensedGeometricFiberDerivedUnit.md) from
   step 2. Let \(J\) be the functor that \(J_0\) induces on derived categories and \(RG_0\) the
   right derived functor of \(G_0\). Then the unit \(L \to RG_0(J L)\) of the derived adjunction
   \(J \dashv RG_0\) is an isomorphism for every bounded constructible complex \(L\) on \(X_0\).
   The proof first treats a constructible sheaf placed in degree \(0\), using step 2. It then
   extends to all of \(D^b_c\) by dévissage, since the objects where the unit is invertible are
   closed under isomorphisms, shifts and extensions.
4. `weilRealizationFullyFaithful_of_condensedDerivedUnit` (in
   `Langlands.Correspondence.Laumon.CondensedGeometricFiberDerivedUnit`) deduces the theorem from
   step 3. If the unit is invertible at \(L\), then \(J\) is bijective on morphisms \(K \to L\).
   So \(J\), restricted to bounded constructible complexes, is fully faithful, and so is Weil
   realization.

Steps 2–4 hold with no hypothesis beyond the statements they start from. The arithmetic input
is step 1.
