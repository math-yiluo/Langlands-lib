# Split Frobenius and its centralizer on rational Tate modules

The theorem `iSup_eigenspace_eq_top_of_split_annihilator` proves that a finite-dimensional semisimple endomorphism with a nonzero split annihilating polynomial has spanning eigenspaces. The sum of the eigenspaces is invariant and admits an invariant complement. Polynomial evaluation commutes with the inclusion of that complement, so the minimal polynomial of the restricted endomorphism divides the split polynomial. A nonzero complement would give a minimal polynomial of positive degree and hence an eigenvector in the complement. This contradicts disjointness.

The theorem `rationalTateFrobenius_iSup_eigenspace_eq_top` applies this result to the scalar extension of `frobeniusMinimalPolynomial`. The theorem `exists_rationalTateFrobenius_split` chooses a splitting prime outside the characteristic and any additional finite set of primes.

The algebra homomorphism `extendRationalTateEndAction` extends the action of \(\operatorname{End}^{0}(A)\) to \(\mathbb Q_\ell \otimes_{\mathbb Q} \operatorname{End}^{0}(A)\). The center of the rational algebra is finite and reduced, so it is a finite product of finite separable fields over \(\mathbb Q\). Its étaleness implies semisimplicity after scalar extension. The image of the action is a quotient of this semisimple algebra. Centrality of the rational Frobenius implies that every element of the image commutes with its action on the Tate module.

The theorem `extendRationalTateEndAction_range_eq_centralizer_of_split` applies the invariant Lagrangian criterion to this image. It assumes a nondegenerate alternating form for which Frobenius is a similitude, and that each invariant Lagrangian is the image of an operator in the scalar-extended endomorphism algebra. Under these hypotheses, at an invertible splitting prime, the image of the endomorphism algebra equals the centralizer of Frobenius. This uses the linear algebra of Tate, *Endomorphisms of abelian varieties over finite fields*, Invent. Math. 2 (1966), §2, Proposition 2, printed pp. 137–138. The construction of invariant Lagrangian images is Proposition 1 in the same section.

## Axiom check

```text
'Langlands.AbelianVariety.iSup_eigenspace_eq_top_of_split_annihilator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.rationalTateFrobenius_iSup_eigenspace_eq_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.exists_rationalTateFrobenius_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianScheme.extendRationalTateEndAction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianScheme.extendRationalTateEndAction_tmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.TateSplitSurjectivity.0.Langlands.AbelianScheme.etale_end0Center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.isSemisimpleRing_extendRationalTateEndAction_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.extendRationalTateEndAction_range_le_centralizer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.extendRationalTateEndAction_range_eq_centralizer_of_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
