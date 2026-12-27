# Pairing the quadratic signs at a root and its double

`DoubleSignsStatement` reduces the product of the norm signs at the symmetric orbits with dual norm $-1$ to the orbits of type R1 with the same conditions. It applies when both the dual norms and the arguments of the signs agree on each pair $x,2x$ in the restricted set.

Let $R$ be a finite Galois root set, stable under negation and excluding zero. Assume doubling is injective on $R$ and that whenever $x,2x\in R$, there is no $y\in R$ with $2y=x$. These properties hold in the setting of [FoldedNormStatement](FoldedNorm.md). The subset `indivisible R` of roots without a half in $R$ is a Galois root set. The flag `typeTwo R x`, testing whether $2x\in R$, is invariant under Galois action and negation.

Write $n_x\in\mathbb C^\times$ for an invariant family and $b_x\in K^\times$ for an equivariant family. Assume `IsSpecial R` for both families, meaning that $n_{2x}=n_x$ and $b_{2x}=b_x$ when both indices belong to $R$. For each symmetric orbit take the [norm sign](OrbitSign.md) of $b_x$ at its chosen representative $x$. The product over symmetric orbits with $n_x=-1$ is unchanged on dropping all orbits for which $x$ has a half or a double in $R$.

The general formula uses only the norm predicate, so no local field assumption or $\chi$-data are required. In [the first variation formula](FirstVariation.md), the arguments are $b_x=A'_x/A_x$ in the units of the pair field. Condition (1.3.10) on the two $a$-data implies `IsSpecial R` for their ratio. Equality of the coroot sums implies the same property for the dual norms.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §1.3 pp. 15–16, especially (1.3.7)–(1.3.10) for the paired types, norms and special auxiliary data.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §3.4 pp. 7–8, Lemma 3.4.1 and its proof for the symmetric orbits with dual norm minus one.
