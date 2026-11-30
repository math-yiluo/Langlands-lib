# A right adjoint of condensed geometric-fibre descent

Module `Langlands.Correspondence.Laumon.GeometricFiberWeilRightAdjoint`, namespace
`Langlands.Henniart.Laumon`.

Let \(\Lambda\) be a commutative monoid object of condensed abelian groups, for instance
`Profinite.padicAlgClRingObj ℓ`, the condensed ring of \(\overline{\mathbb Q}_\ell\). Let \(k\) be a
finite field and `f : X₀ ⟶ Spec k` a scheme over \(k\). Write \(p : \overline X \to X_0\) for the
projection of the geometric fibre (`f.geometricFiberProj`) and \(\mathrm{Fr}\) for the geometric
Galois Frobenius automorphism of \(\overline X\) (`f.geometricGaloisFrobenius`).

Condensed geometric-fibre descent is the functor

\[ J_0 = \texttt{geometricFiberWeilLowerStar}\ \Lambda\ f \]

of weil-conjectures (`WeilConjectures/WeilSheaf/CondensedModelWeil.lean`). It goes from
condensed \(\Lambda\)-modules on the pro-étale site of \(X_0\) to pairs \((M, \varphi)\) of a
condensed \(\Lambda\)-module \(M\) on \(\overline X\) and an isomorphism
\(\varphi : (\mathrm{Fr}^{-1})_* M \cong M\) (`Endofunctor.IsoAlgebra (lowerStar Λ Fr⁻¹)`). It
sends \(N\) to \(p^* N\) with the structure isomorphism
`geometricFiberProjLowerStarFrobeniusIso Λ f : p^* ⋙ (Fr⁻¹)_* ≅ p^*`, which comes from
\(p \circ \mathrm{Fr} = p\) (in Lean `Fr ≫ p = p`, weil-conjectures'
`Scheme.Hom.geometricGaloisFrobenius_hom_comp_geometricFiberProj`). This module gives it a right
adjoint.

## Declarations

- `geometricFiberWeilLowerStar_eq_ofCompIso`: \(J_0\) equals
  `Langlands.IsoAlgebra.ofCompIso (geometricFiberProjLowerStarFrobeniusIso Λ f)`
  (module `Langlands.CategoryTheory.IsoAlgebraInvariants`). The two functors are defined by the
  same data, and the proof is `rfl`.
- `geometricFiberWeilLowerStarRightAdjoint Λ f` is
  `Langlands.IsoAlgebra.ofCompIsoRightAdjoint` for this isomorphism and weil-conjectures'
  adjunction `upperStarLowerStarAdjunction Λ p : p^* ⊣ p_*` of module objects. It sends a pair
  \((M, \varphi)\) to the Frobenius invariants of \(p_* M\). These are the equalizer of the
  identity and the automorphism \(p_* M \to p_*(\mathrm{Fr}^{-1})_* M \to p_* M\). Its first
  arrow is the mate of the inverse of the structure isomorphism of \(J_0\), and its second is
  \(p_* \varphi\).
- `geometricFiberWeilLowerStarAdjunction Λ f : geometricFiberWeilLowerStar Λ f ⊣
  geometricFiberWeilLowerStarRightAdjoint Λ f` is `Langlands.IsoAlgebra.ofCompIsoAdjunction`.
  It needs \((\mathrm{Fr}^{-1})_*\) to be an equivalence, which is weil-conjectures' instance
  `isEquivalence_lowerStar` for the pushforward along an isomorphism
  (`WeilConjectures/WeilSheaf/CondensedModelWeilDerived.lean`). It also needs the category of
  module objects on \(X_0\) to have equalizers; it is abelian.
- The right adjoint is additive: \((\mathrm{Fr}^{-1})_*\) and \(p_*\) are additive
  (weil-conjectures' `lowerStar_additive`).

This module does not compute the right derived functor of this right adjoint.

The declarations of weil-conjectures used here are those of commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`.
