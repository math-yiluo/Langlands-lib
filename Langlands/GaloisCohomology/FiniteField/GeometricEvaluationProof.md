# Evaluating continuous first cohomology at geometric Frobenius

`Langlands.ProfiniteCohomology.geometricEvaluation` proves
`GeometricEvaluationStatement`. The Frobenius convention is the one in
[the statement](GeometricEvaluation.md), motivated by Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§8.1.3–4 and 8.1.11.

## The generator

Let $k$ be finite and $G=\operatorname{Gal}(\bar k/k)$. The theorem
`finiteField_absoluteGaloisGroup` supplies an automorphism $\varphi$ acting
by $x\mapsto x^{|k|}$ and a topological group isomorphism
$e:G\to\widehat{\mathbf Z}$ taking $\varphi$ to the image of $1$.
By `isZHatGenerator_frobenius_one` this image is a generator of
$\widehat{\mathbf Z}$-type. Transport along $e^{-1}$ gives the same property
for $\varphi$.

`FiniteField.geometricFrobenius_eq_iff` identifies geometric Frobenius
$\sigma$ with $\varphi^{-1}$. The lemma `IsZHatGenerator.inv` checks both
parts of the generator property under inversion. The subgroup of integer
powers stays the same. For each $n>0$, negating the homomorphism to
$\mathbf Z/n$ preserves its open kernel and sends $\varphi^{-1}$ to $1$.
This proves `isZHatGenerator_geometricFrobenius`.

## The equivalence

For a smooth representation $A$, let $A_\sigma=A/(\sigma-1)A$.
Apply the image assertion of `h1EvalTorsion` from
`Langlands.Cohomology.Profinite.H1TorsionProof` to $G$ and $\sigma$.
It says that $y\in A_\sigma$ lies in the image of `H1Eval A σ` if and only
if $y$ has finite additive order. The forward implication lets us restrict
the codomain to the torsion subgroup of $A_\sigma$, and the reverse
implication proves surjectivity onto that subgroup. Injectivity follows
from `H1Eval_injective` using density of the powers of $\sigma$.
This works without a torsion hypothesis on $A$.

`AddEquiv.ofBijective` keeps this restricted map as its forward map.
Consequently `H1Eval_cohomology_class_apply` gives, after forgetting the
torsion membership proof,
$$
  [z]\longmapsto [z(\sigma)].
$$
Choosing the geometric generator before evaluating fixes the sign, since
$z(\sigma^{-1})=-\sigma^{-1}z(\sigma)$ represents $-[z(\sigma)]$ in
$A_\sigma$.
