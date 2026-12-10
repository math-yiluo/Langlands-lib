# Polarization degree on a half-rank Tate quotient

`fieldMumfordDegreeIndex` is the dimension of the space of sections of a line bundle after base change to the algebraic closure. For an ample bundle, this dimension is positive and its square is the degree of the Mumford homomorphism. The proof uses the Euler-characteristic square formula, vanishing of the higher cohomology of an ample line bundle, and preservation of native rank by base change. An isogeny multiplies this section count by its degree when it pulls back an ample bundle.

For a prime-power quotient with isotropic subgroup of order \((\ell^n)^g\), `TatePrimeQuotient.exists_polarization_same_degree` takes the polarization obtained by dividing the reverse pullback of the original polarization by \(\ell^n\). The reverse isogeny has degree \((\ell^n)^g\), so the pulled-back line bundle has section count \((\ell^n)^g\) times the original count. Comparing its squared count with the degree of the polarization after multiplication by \(\ell^n\), and cancelling the common factor \((\ell^n)^{2g}\), proves equality of the polarization degrees.

The degree comparison is used in Tate, *Endomorphisms of Abelian Varieties over Finite Fields*, Invent. Math. 2 (1966), §2, Proposition 1, pp. 136–137.

## Axiom check

```text
'_private.Langlands.AbelianVariety.FiniteField.TateQuotientPolarizationDegree.0.Langlands.AbelianScheme.PolarizedFiniteLevel.hasDegreeSquare_mumford_algClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.TateQuotientPolarizationDegree.0.Langlands.AbelianScheme.PolarizedFiniteLevel.finrank_baseChange_isogeny' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.PolarizedFiniteLevel.fieldMumfordDegreeIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.PolarizedFiniteLevel.fieldMumfordDegreeIndex_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.PolarizedFiniteLevel.hasDegreeSquare_lineBundleMumford' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.PolarizedFiniteLevel.fieldMumfordDegreeIndex_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.TatePrimeQuotient.exists_polarization_same_degree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
