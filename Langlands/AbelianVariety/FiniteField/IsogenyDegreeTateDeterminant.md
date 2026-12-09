# Isogeny degree and the Tate determinant

Fix an abelian scheme over a field, an algebraically closed field-valued
point of the base, and a prime \(\ell\) invertible at that point.
For an endomorphism that is an isogeny, `norm_degree_eq_norm_det` equates
the \(\ell\)-adic norm of its degree and the \(\ell\)-adic norm of its
determinant on the rational Tate module. `det_eq_zero_of_not_isogeny`
gives determinant zero for a non-isogeny.

`rationalFibreEquiv` uses the prime-adic Tate base-change equivalence and
restriction along the identity on the underlying geometric test scheme.
`rationalFibreEquiv_map` intertwines the maps of abelian schemes.
Conjugation therefore preserves the Tate determinant under passage to the
geometric fibre, and finite flat rank is preserved by the same pullback.
Over the algebraically closed field, the kernel cardinality differs from
the rank by a power of the exponential characteristic. That power has
\(\ell\)-adic norm one, and `isogenyKernelCardTateDeterminant` compares
the norm of the cardinality with the norm of the determinant.

For vanishing, a nonzero determinant makes the rational Tate map
surjective. A lift of a Tate vector has a multiple by an \(\ell\)-power
lying in the integral Tate module. Taking a deeper coordinate gives a
preimage of the original torsion point. Prime-to-characteristic torsion
density then makes the closed image of the proper endomorphism equal to
the entire geometric fibre. A surjective endomorphism there is an
isogeny. Finiteness, flatness and surjectivity descend along the faithfully
flat quasi-compact field extension.

The valuation comparison is the first step of Mumford, *Abelian Varieties*,
2nd ed. (1974), §19, Theorem 4, printed pp. 180–181. The non-isogeny
case uses the coordinate-transition lemma
`TateDeterminantNonzeroSurjective.toSection_evaluation_add` and the
density theorem `Tate.PrimePowerTorsion.dense_locus_of_ne_zero`.

## Axiom check

```text
'Langlands.AbelianScheme.Tate.PrimeAdic.rationalFibreEquiv_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianScheme.Tate.PrimeAdic.det_rationalMap_fibre' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.IsogenyDegreeTateDeterminant.0.Langlands.AbelianScheme.surjective_of_rationalMap_algebraicallyClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.IsogenyDegreeTateDeterminant.0.Langlands.AbelianScheme.norm_degree_eq_norm_det_algebraicallyClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianScheme.norm_degree_eq_norm_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianScheme.det_eq_zero_of_not_isogeny' depends on axioms: [propext, Classical.choice, Quot.sound]
```
