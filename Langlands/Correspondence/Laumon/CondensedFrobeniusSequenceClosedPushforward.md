# The Frobenius sequence under pushforward along a closed immersion

Module `Langlands.Correspondence.Laumon.CondensedFrobeniusSequenceClosedPushforward`, namespace
`Langlands.Henniart.Laumon`.

## Setting

\(\Lambda\) is a commutative condensed ring, \(k\) a finite field, \(t : X_0 \to \operatorname{Spec} k\)
a morphism of schemes and \(i : Z \to X_0\) a closed immersion. The geometric fibres
(weil-conjectures' `Scheme.Hom.geometricFiber`) are \(\overline X\) of \(t\) and \(\overline Z\)
of \(t \circ i\) (in Lean `i ≫ t`), with projections \(p : \overline X \to X_0\) and
\(q : \overline Z \to Z\). The map \(\bar\imath : \overline Z \to \overline X\) is
`Scheme.Hom.geometricFiberMap i rfl`, the base change of \(i\). The square
\(\bar\imath ; p = q ; i\) is cartesian (`Scheme.Hom.isPullback_geometricFiberMap`).

For module objects over \(\Lambda\), `IsoAlgebra.frobeniusSequence` at \(N\) on \(Z\) is taken
for the adjunction `upperStarLowerStarAdjunction Λ q` and the Frobenius isomorphism
`geometricFiberProjLowerStarFrobeniusIso Λ (i ≫ t)`. At \(i_* N\) on \(X_0\) it is taken for
`upperStarLowerStarAdjunction Λ p` and `geometricFiberProjLowerStarFrobeniusIso Λ t`.

## Results

- `isIso_unit_upperStar_lowerStar_geometricFiberMap`: the unit of
  \(\bar\imath^* \dashv \bar\imath_*\) is an isomorphism at \(p^*(i_* N)\). *Proof.* Weakly
  étale base change (weil-conjectures' `isIso_lowerStarBaseChange_of_isPullback`, for the weakly
  étale \(p\) and \(q\)) gives \(p^* i_* N \cong \bar\imath_* q^* N\). The counit of
  \(\bar\imath^* \dashv \bar\imath_*\) is an isomorphism because \(\bar\imath\) is a closed
  immersion (`isIso_upperStarLowerStarAdjunction_counit_of_isClosedImmersion`). By the triangle
  identity the unit is then an isomorphism at every \(\bar\imath_* M\), and so at every object
  isomorphic to one (Mathlib's `NatTrans.isIso_app_iff_of_iso`).
- `frobeniusSequence_lowerStar_of_isClosedImmersion`. Assume \(i_*\) and \(\bar\imath_*\)
  preserve finite colimits. If \(N\) satisfies `IsoAlgebra.frobeniusSequence` along
  \(t \circ i\), then \(i_* N\) satisfies it along \(t\). *Proof.* Apply
  `Langlands.IsoAlgebra.frobeniusSequence_map_of_lift`
  (`Langlands.CategoryTheory.IsoAlgebraFrobeniusSequenceLift`) with the following data:
  - the adjunctions `I ⊣ Iₛ` and `J ⊣ Jₛ` are \(i^* \dashv i_*\) and
    \(\bar\imath^* \dashv \bar\imath_*\);
  - `γ` is `lowerStarGeometricFiberMapCompFrobeniusIso Λ i rfl`, the Frobenius exchange
    isomorphism of \(\bar\imath_*\);
  - `γ'` is its mate `upperStarGeometricFiberMapCompFrobeniusIso Λ i rfl`, with the mate
    relation `Endofunctor.IsoAlgebra.mateEquiv_leftMateIso_inv`;
  - `ζ` is the pullback comparison `geometricFiberUpperStarComparison Λ i rfl`, with components
    \(q^*(i^* M) \cong \bar\imath^*(p^* M)\) for \(M\) on \(X_0\) (in Lean's diagrammatic
    notation, `i^* ⋙ q^* ≅ p^* ⋙ ī^*`). Its Frobenius compatibility is weil-conjectures'
    `upperStarWeilCompatible Λ i rfl`.

  The unit condition is the previous lemma, and the counit condition holds because \(i\) is a
  closed immersion. For acyclicity, \(\bar\imath_*\) preserves injective objects, as a right
  adjoint of \(\bar\imath^*\), which preserves monomorphisms. With
  \(\bar\imath_* ; p_* \cong q_* ; i_*\) (from `lowerStarComp` and `lowerStarCongr`),
  `Langlands.IsoAlgebra.rightAcyclic_map_of_iso` turns \(q_*\)-acyclicity of \(q^* N\) into
  \(p_*\)-acyclicity of \(\bar\imath_* q^* N \cong p^* i_* N\).

## Lean form

The module removes the instances `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, as the statement modules of
`Langlands.Correspondence.Laumon` do. The results are stated for an arbitrary commutative
condensed ring \(\Lambda\). The declarations of weil-conjectures used here are those of commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`.
