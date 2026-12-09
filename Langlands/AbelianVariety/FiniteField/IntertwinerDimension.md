# Dimension of a space of intertwiners

For endomorphisms \(a\) of \(V\) and \(b\) of \(W\) over a commutative ring \(R\), `linearIntertwiners a b` is the kernel on \(\operatorname{Hom}_R(V,W)\) of the map \(u\mapsto bu-ua\). For finite free modules, `extendLinearMapsEquiv` identifies extension of scalars on the Hom module with Hom between the extended modules. The equivalence matches the bases of elementary maps and sends \(s\otimes u\) to \(s\) times the extension of \(u\). This formula identifies the two difference maps after scalar extension. Flatness then identifies their kernels via `extendLinearIntertwiners`.

Over an algebraically closed field, the eigenspaces of each semisimple operator form an internal direct sum. The proof takes bases of these eigenspaces and collects them into bases of \(V\) and \(W\). If the eigenvalues on these bases are \(\alpha_i\) and \(\beta_j\), the elementary map sending the \(i\)-th basis vector to the \(j\)-th basis vector has eigenvalue \(\beta_j-\alpha_i\) for the difference map. Its matrix is therefore diagonal. The eigenspace at zero is the kernel, and for this diagonal matrix its dimension is the multiplicity of zero in the characteristic polynomial. This is the number of ordered pairs with \(\beta_j=\alpha_i\), with multiplicity, as expressed by `finrank_linearIntertwiners_eq_matchingRootPairs`.

`finrank_linearIntertwiners_eq_of_charpoly` compares semisimple pairs over two characteristic-zero fields whose characteristic polynomials come from the same pair \(p,q\) in \(\mathbb Q[X]\). After scalar extension to either algebraic closure, the mapped minimal polynomial still annihilates each extended operator. That polynomial is separable, so the extended operator stays semisimple. The splitting field of \(pq\) over \(\mathbb Q\) embeds into either algebraic closure. Under these embeddings the multiset of roots of each split polynomial maps to the multiset of roots of its image. Injectivity preserves equality of roots, so the two counts agree.

This is the linear algebra used in Tate, *Endomorphisms of Abelian Varieties over Finite Fields*, Invent. Math. 2 (1966), §2, pp. 138–139, equations (4) and (5). Over a splitting field each irreducible rational factor contributes its degree times the product of its multiplicities in \(p\) and \(q\), since irreducible rational polynomials are separable.

## Axiom check

```text
'Langlands.AbelianVariety.mem_linearIntertwiners_iff' depends on axioms: [propext, Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.IntertwinerDimension.0.Langlands.AbelianVariety.extendLinearMaps_tmul' depends on axioms: [propext,
 Quot.sound]
'Langlands.AbelianVariety.extendLinearMapsEquiv_tmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.IntertwinerDimension.0.Langlands.AbelianVariety.exists_eigenbasis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.IntertwinerDimension.0.Langlands.AbelianVariety.toMatrix_eq_diagonal_of_eigenbasis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.IntertwinerDimension.0.Langlands.AbelianVariety.charpoly_roots_of_eigenbasis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.IntertwinerDimension.0.Langlands.AbelianVariety.intertwiningDifference_eigenbasis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.IntertwinerDimension.0.Langlands.AbelianVariety.multisetProduct_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.finrank_linearIntertwiners_eq_matchingRootPairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.IntertwinerDimension.0.Langlands.AbelianVariety.matchingRootPairs_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.IntertwinerDimension.0.Langlands.AbelianVariety.isSemisimple_baseChange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.IntertwinerDimension.0.Langlands.AbelianVariety.matchingRootPairs_map_rat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.IntertwinerDimension.0.Langlands.AbelianVariety.charpoly_baseChange_rat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.IntertwinerDimension.0.Langlands.AbelianVariety.finrank_linearIntertwiners_eq_of_rational_charpoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.finrank_linearIntertwiners_eq_of_charpoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
