# The perfect Cartier pairing on primitive Witt covectors

Write $W=W(k)$, $L=\operatorname{Frac}(W)$, and $M(T)$ for the primitive Witt covectors of a finite commutative group scheme $T$ killed by a power of $p$. The pairing identifies $M(T^D)$ with $\operatorname{Hom}_W(M(T),L/W)$ for the actual Cartier dual $T^D$.

## Construction and perfectness

The proof applies `CartierDual.pairing_of_reconstruction` to affine point reconstruction. In `CartierSeriesComparison` a linear form with values in the eventually zero covectors of $k$ gives a family of covector evaluations via diagonal Witt series. These evaluations intertwine Frobenius and Verschiebung. Affine reconstruction gives a unique point having those evaluations. After extension to an algebraic closure, weighted sums of the evaluations vanish for the selected families of roots. Uniqueness of points makes the corresponding norm products trivial. The normalized point construction gives a primitive covector on the dual group. Detection by the series coefficients gives an injection.

`CartierPairingBidual` applies that injection to $T^D$ and uses the map from the double dual on primitive covectors. Together with the torsion embedding and the perfect field coefficient comparison, this bounds the length of $M(T^D)$ by that of $M(T)$. The image of the comparison for $T$ has length at least that of $M(T)$, again by the torsion embedding. Finite length thus makes the comparison surjective. `CartierPairingReductionProof` inverts it and changes coefficients to $L/W$.

## Operators and pullback

Let $\sigma$ denote the Witt Frobenius extended to $L$. For $y\in M(T^D)$ and $x\in M(T)$, any $z\in L$ representing $\langle y,Vx\rangle$ gives the representative $\sigma z$ of $\langle Fy,x\rangle$. If $z$ represents $\langle y,Fx\rangle$, then $\sigma^{-1}z$ represents $\langle Vy,x\rangle$. These follow from the two comparison identities and Frobenius compatibility of the coefficient isomorphism. Inverting the natural comparison also gives $\langle (f^D)^* y,x'\rangle=\langle y,f^*x'\rangle$ for every $f:T\to U$ and $x'\in M(U)$.

For the torsion dual and natural equivalence see J.-M. Fontaine, *Groupes p-divisibles sur les corps locaux*, Astérisque 47–48 (1977), III §5.2, printed pp. 155–157, and §5.3, pp. 157–160, especially Corollary 2 on p. 160.
