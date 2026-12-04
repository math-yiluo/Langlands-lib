# Classical right derived images from pro-étale derived base change

Take a commutative square \(g'\colon X'\to X\), \(f'\colon X'\to Y'\),
\(f\colon X\to Y\), \(g\colon Y'\to Y\), and a commutative condensed
coefficient ring \(\Lambda\). For a module object \(M\) over \(\Lambda_X\),
`Langlands.ProEtale.RightDerivedLowerStarBaseChange` is the existence, in each
degree \(n\geq 0\), of an isomorphism
\[
g^*(R^n f_* M)\ \cong\ R^n f'_*(g'^* M).
\]
The theorem `rightDerivedLowerStarBaseChange_nonempty_iso` proves it if the
derived base-change map at \(M[0]\) is invertible.

The proof applies degree-\(n\) cohomology to the exchange isomorphism
\(Lg^*Rf_*(M[0]) \cong Rf'_*Lg'^*(M[0])\). Exact pullback computes the
derived pullback, commutes with cohomology, and carries \(M[0]\) to
\((g'^* M)[0]\) along \(g'\). On both sides
`Functor.homologyRightDerivedFunctorObjSingleFunctorIso` identifies the
cohomology of derived pushforward on a sheaf in degree zero with its
classical right derived image.

The comparisons come from
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar`
and `WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.PlusCompatibility`
at `a25955cde4f85f67bef3149a6efc3efe20c22132`.
