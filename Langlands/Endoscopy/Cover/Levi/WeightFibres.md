# Complementary roots over a nonzero central weight

T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. **148** (2026), pp. 1279–1280, Lemma 6.1.6(1), (4) and
Fact 6.1.7(2) (`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`),
uses the multiplicity $n_\beta$ of a nonzero weight $\beta$ of the
connected central torus $Z$ of $M$ in $\operatorname{Lie}(G)$.

`leviWeightSpace` uses the adjoint action of $Z_K$ through the actual
composite $Z\to M\to G$, where $K/F$ splits $Z$. `leviWeightMultiplicity`
is the dimension over $K$ of this space. It depends on no choice of maximal
torus. `rootFinset K (z ≫ i)` is defined for this inclusion too.
`LeviWeightFibresStatement` specifies that its elements are exactly the
nonzero characters with nontrivial weight space and that they form a signed
set stable under $\operatorname{Aut}_F K$. The multiplicity is positive
there and invariant under negation and the field action.

For every maximal torus $S$ of $M$ splitting over $K$ and the inclusion
$t:Z\to S$, the statement identifies the roots of $M$ with the ambient
roots restricting to zero. This is the root-space form of $C_G(Z)=M$.
Restriction $t^*$ on complementary roots is constant on $\Omega(S,M)$-orbits
because $Z$ is central in $M$. Its image is exactly the set of nonzero
central weights, and

$$
  \#\{\alpha\in R(S,G)\setminus R(S,M):t^*\alpha=\beta\}
    =\dim_K\operatorname{Lie}(G_K)_\beta.
$$

This dimension formula makes the independence in Lemma 6.1.6(1) explicit
for all tori over a common splitting field. It follows mathematically by
decomposing the $\beta$-space into the one-dimensional absolute root
spaces above $\beta$. Each root is counted once, even if several roots
lie in a single Weyl orbit. This statement concerns the weight set and
multiplicities underlying the map in part (4).
