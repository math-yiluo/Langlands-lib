# Central elements in the cameral comparison

The argument for Proposition 2.4.7 in B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), pp. 36–37, uses the image of the centre in the cameral description. This module gives an explicit formula for it, derived from the conjugation normalization in `Cameral.IsComparison`. The formula holds on the full cover, even with nilpotents in the test algebra.

Write $S$ for the coordinate algebra of the toral Lie algebra and $C$ for its Weyl invariants. For a torus point $t$ over a $C$-algebra $A$ equipped with a $k$-algebra structure, `Cameral.constantSection` sends a character $\lambda$ to the unit $1\otimes\lambda(t)$ of $S\otimes_C A$. This uses just the homomorphism of units induced by the right tensor inclusion. It is a character homomorphism. Weyl equivariance is not assumed for an arbitrary $t$.

Suppose the algebra structures are compatible, the characteristic satisfies `GoodCharacteristic`, the action represents the adjoint action, and the characteristic map and Kostant section satisfy `IsCharacteristicMap` and `IsKostantSection`. Let $a\in J(A)$ project to the image in $G(A)$ of $t$ and suppose this image belongs to the functorial centre. For any normalized comparison $j$, `IsComparison.center` gives

$$
 j_A(a)(\lambda)=1\otimes\lambda(t).
$$

`IsComparison.center_eq_constantSection` packages this equality as an equality of character homomorphisms. `IsComparison.center_root` starts just with a central projection and obtains such a $t$ together with the equality and triviality of all roots in the cover ring. The last step uses `splitRootKernelCenter`, identifying the centre with the common kernel of the roots of the split maximal torus.

## Proof of the formula

1. For a toral lift $x$ with invertible discriminant, suppose a conjugator carries its toral tangent to the Kostant section. The comparison formula then applies. Centrality cancels the conjugation and the torus inclusion is monic, so the torus point appearing in that formula is $t$. Such a conjugator exists over an algebraic closure $K$ of the fraction field of $S$ by regular semisimple conjugacy, since the characteristic map agrees on the two elements. The conjugator and the resulting formula also base change to $K$-algebras.
2. For an arbitrary toral lift $y:S\to A$, vary the lift over $D=S\otimes_k A$ using the left inclusion, keeping the central element via the right inclusion. It lifts to the regular centralizer over $D$ because central elements fix every Lie algebra element under the adjoint action. Apply the preceding computation after the injection $D\to K\otimes_k A$, which is injective by flatness over the field. Naturality and injectivity give the evaluated character formula in $D$. Specialize via $s\otimes a'\mapsto y(s)a'$. Equality of projections identifies the specialized point with the original one by monicity of the stabilizer inclusion.
3. Apply this evaluated formula over $S\otimes_C A$ with the tautological toral lift and the right inclusion of $A$. The lemma `comparison_evaluation` transports the evaluation by naturality. On pure tensors this evaluation is the identity, giving the asserted cover-ring equality.
