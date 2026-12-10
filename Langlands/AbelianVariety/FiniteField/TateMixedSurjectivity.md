# Mixed Tate intertwiners at a splitting prime

`extendRationalTateHomMap` extends the rational Tate action on \(\operatorname{Hom}^0(A,B)\) from \(\mathbf Q\) to \(\mathbf Q_\ell\).

`finrank_rationalTateHomFrobenius_le_of_split` bounds the dimension of rational Frobenius intertwiners between \(A\) and \(B\) by the rank of the integral homomorphism group. It applies over a finite field at a prime invertible in that field where the Frobenius minimal polynomial of \(P=A\times B\) splits. The theorem assumes finite free integral Hom and finite-dimensional rational endomorphisms of \(P\).

Write \(i_A,i_B\) for the factor inclusions and \(p_A,p_B\) for the projections. A mixed intertwiner \(f\) extends to the Tate endomorphism \(T(i_B) f T(p_A)\) of \(P\). Frobenius naturality for \(i_B,p_A\) puts it in the centralizer. At a splitting prime the centralizer equality expresses this operator in the image of the scalar-extended endomorphism algebra. Composing with \(T(i_A)\) on the right and \(T(p_B)\) on the left recovers \(f\). The same composition on each pure tensor comes from the rational morphism \(p_B\circ e\circ i_A\), so the mixed intertwiners lie in the range of the scalar-extended rational Hom map. Scalar extension preserves the Hom rank, giving the dimension bound. Tate gives the product reduction in *Endomorphisms of Abelian Varieties over Finite Fields*, Invent. Math. 2 (1966), §1, Lemma 3, p. 135. Section 2, pp. 137–139, establishes the splitting-prime comparison and invokes the product reduction on p. 138.

## Axiom check

```text
'_private.Langlands.AbelianVariety.FiniteField.TateMixedSurjectivity.0.Langlands.AbelianVariety.rationalTateMap_intertwines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.extendRationalTateHomMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.TateMixedSurjectivity.0.Langlands.AbelianVariety.rationalTateHomFrobenius_le_range_of_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.finrank_rationalTateHomFrobenius_le_of_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
