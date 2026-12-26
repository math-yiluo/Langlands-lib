# Proof of torsion for geometric Weyl elements

The module proves
[`GeometricWeylTorsionStatement`](GeometricWeylTorsion.md) as the theorem
`geometricWeylTorsion`. Over the separable closure $K$ of a field $k$ of
characteristic zero, an element $y\in H(K)$ normalizing the image $U$ of
$T(K)$ under a maximal torus $t\colon T\to H$ of a connected reductive group
satisfies $y^m\in U$ for some $m>0$.

## Proof

1. **The coefficient field.** $K$ = `SeparableClosure k` has characteristic
   zero, hence is perfect, and it is separably closed. Mathlib's instance
   `IsSepClosed.isAlgClosed_of_perfectField` makes it algebraically closed.
2. **Base change.** Write $H_K$ for `baseChanged k K H`, $T_K$ for the base
   change of $T$ along `baseMap k K`, and $t_K\colon T_K\to H_K$ for the base
   change of $t$. Base change preserves the hypotheses needed below.
   - $H_K$ is connected reductive (`connectedReductiveFieldExtensionStatement`).
   - $t_K$ is a maximal torus (`maximalTorusBaseChangeForward`, the forward
     direction of Milne, *Algebraic Groups*, Theorem 17.82).
   - $t_K$ is a split subtorus, because tori over an algebraically closed
     field are split (`IsTorus.isSplitTorus_of_finiteGaloisSplitting` with
     `torusFiniteGaloisSplitting`).
3. **Comparison of points.** Let $e$ = `baseChangeCoeffEquiv k K H`, the
   isomorphism from the rational points of $H_K$ to $H(K)$. Let $T'$ be the
   rational points of the range of $t_K$. The lemma
   `GeometricWeylTorsionProof.mem_range_iff` shows that $x\in T'$ exactly when
   $e(x)\in U$. It uses the naturality of these comparisons
   (`baseChangeCoeffEquiv_map`) and the bijectivity of the comparison for $T$.
   Hence $y'=e^{-1}(y)$ normalizes $T'$ in the rational points of $H_K$.
4. **Finiteness of the Weyl group.** By `torusWeylPointsFinite` (over the
   algebraically closed field $K$), the quotient of the normalizer of $T'$ by
   its centralizer is finite. The class of $y'$ in this finite group has
   finite order $m>0$ (`isOfFinOrder_of_finite`), so $y'^m$ centralizes $T'$.
5. **Self-centralizing torus.** Over the infinite field $K$, the abstract
   centralizer of $T'$ equals `centralizerPoints t_K`
   (`normalizerPointsInfiniteField`, for the split subtorus $t_K$). That group
   lies in the base points of `torusCentralizer t_K`
   (`centralizerPoints_le_torusCentralizer`), and `torusCentralizer t_K` is the
   range of $t_K$ (`maximalTorusCentralizer`, Milne, Corollary 17.84). So
   $y'^m\in T'$.
6. **Conclusion.** By step 3, $y^m=e(y'^m)\in U$.
