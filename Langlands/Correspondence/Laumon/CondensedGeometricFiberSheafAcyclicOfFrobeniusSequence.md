# Frobenius invariants of constructible sheaves from the Frobenius sequence

Module `Langlands.Correspondence.Laumon.CondensedGeometricFiberSheafAcyclicOfFrobeniusSequence`,
namespace `Langlands.Henniart.Laumon`. Notation is as on the pages of
`Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequence` and
`Langlands.Correspondence.Laumon.CondensedGeometricFiberSheafAcyclic`: \(\Lambda\) is
`Profinite.padicAlgClRingObj ℓ` and \(p\) is the projection of the geometric fibre. \(J_0\) is
condensed geometric-fibre descent and \(G_0\) its right adjoint, and \(\psi_M\) is the Frobenius
automorphism of \(p_* p^* M\).

## Results

- `geometricFiberWeilLowerStarRightAdjoint_rightAcyclic_obj`: for every finite field \(k\),
  prime \(\ell\), `X : Over (Spec k)` and module `M` on `X.left`, suppose \(\psi_M - 1\) is an
  epimorphism (`IsoAlgebra.TransportAutSubIdEpi`) and \(p^* M\) is acyclic for \(p_*\). Then
  \(J_0 M\) is acyclic for \(G_0\):
  `(geometricFiberWeilLowerStarRightAdjoint Λ X.hom).rightAcyclic ((geometricFiberWeilLowerStar Λ X.hom).obj M)`.
  No hypotheses on `X` or on \(\ell\) are needed beyond those of the definitions.
- `condensedGeometricFiberSheafAcyclic_of_frobeniusSequence`:
  `CondensedGeometricFiberFrobeniusSequenceStatement` implies
  `CondensedGeometricFiberSheafAcyclicStatement`.

## Proof

The functors are instances of the general constructions of
`Langlands.CategoryTheory.IsoAlgebraInvariants`. By definition
\(G_0 = \texttt{ofCompIsoRightAdjoint}\ e\ (\texttt{upperStarLowerStarAdjunction}\ \Lambda\ p)\)
with \(e = \texttt{geometricFiberProjLowerStarFrobeniusIso}\ \Lambda\ \texttt{X.hom}\). The pair
\(J_0 M\) has underlying object \(p^* M\). The first result is therefore
`Langlands.IsoAlgebra.ofCompIsoRightAdjoint_rightAcyclic`
(`Langlands.CategoryTheory.IsoAlgebraInvariantsAcyclic`) applied to \(K = J_0 M\). Its instance
hypotheses are found by instance search:

- the pairs for \((\mathrm{Fr}^{-1})_*\) on \(\overline X\) and the modules on \(\overline X\)
  have injective resolutions;
- \(p^*\) preserves monomorphisms;
- coproducts indexed by \(\mathbb Z\) exist in the modules on \(\overline X\) and are exact.

For the second result, items 2 and 3 of the Frobenius sequence statement give the acyclicity
of \(J_0 M\) by the first result, and item 1 is the unit condition of
`CondensedGeometricFiberSheafAcyclicStatement` verbatim.
