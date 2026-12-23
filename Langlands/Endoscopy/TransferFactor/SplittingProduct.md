# Corrected representatives for a splitting

The namespace `Langlands.Endoscopy.TransferFactor.Splitting` works with a split
pinning `p` of an affine group scheme over a field $K$. For a root $\alpha_i$,
`corootValue p i` is the homomorphism $c\mapsto\alpha_i^\vee(c)$ on $K^\times$.
Given a family $A$ of field units indexed by the roots and a normalizer-valued
function $n$ on the Weyl group, `torusPart` and `corrected` are respectively

$$
 x(A,w)=\prod_{\alpha_i>0,\ w^{-1}\alpha_i<0}\alpha_i^\vee(A_i),
 \qquad m(A,w)=x(A,w)n(w).
$$

The second expression uses the inclusion of torus points into group points.
The definitions impose no conditions on $A,n$.

## Multiplication law

Assume `IsCanonicalTitsSection p n`, that $n(u)$ acts on characters by $u$,
that $A_{-i}=-A_i$ (with $-i$ denoting the index of the opposite root), and
that $B_i=A_{u i}$. Then `corrected_mul` proves

$$
 m(A,u)m(B,v)=m(A,uv).
$$

The proof of `coroot_comp_normalizingAut` uses the perfect pairing of the
root datum to deduce the action on coroots from the action on characters.
Thus conjugation by $n(u)$ moves the factors of $x(B,v)$ to their images
under $u$. The lemma `map_product` reindexes that product. Write $P,Q,R$
for positivity of $\alpha$, $u^{-1}\alpha$, $(uv)^{-1}\alpha$, respectively.
The first torus product uses $P\land\neg Q$, and the transported second one
uses $Q\land\neg R$. In `change_product` the part of the second product with
$\neg P$ is reindexed by opposition. For $P\land\neg Q\land R$ this yields a
pair of factors which cancel with the sign of the canonical section, since

$$
 \alpha^\vee(A_\alpha)(-\alpha)^\vee(-A_\alpha)\alpha^\vee(-1)=1.
$$

The remaining factors give exactly the product for $P\land\neg R$. This
argument works in characteristic two as well. The existence of a canonical
section is a separate assertion in `CanonicalTitsProduct`.

## Origin

The formulas come from Langlands and Shelstad, *On the definition of transfer
factors* (1987), §§2.1–2.3, especially Lemmas 2.1.A and 2.2.A, PDF pp. 8–12
(`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).
The multiplication identity isolates the Weyl group calculation by carrying the
coefficient family as an argument. This allows the same calculation for a
change of conjugating point and for a Galois translate of the splitting data.
