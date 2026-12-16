# The corrected index for $2\mathbb Z$ and $3\mathbb Z$

`Langlands.Endoscopy.Nonstandard.annihilatorIndexInt` proves
[`AnnihilatorIndexIntStatement`](AnnihilatorIndex.md#rank-one). Set
$S_1=2\mathbb Z$ and $S_2=3\mathbb Z$. Write $K(S)$ for the group of complex
characters of $\mathbb Z$ trivial on $S$ and $K_i=K(S_i)$. The corrected
ratio is $2/3$.

## Counting cosets in each lattice

Mathlib's `A.relIndex B` counts cosets of $A\cap B$ in $B$.
For $A=a\mathbb Z$ and $B=b\mathbb Z$ with positive $a,b$,
`Int.relIndex_zmultiples_mul` gives

$$
 [B:A\cap B]\gcd(a,b)=a.
$$

Since $\gcd(2,3)=1$, applying the lemma in both orders gives
`S₁.relIndex S₂ = 2` and `S₂.relIndex S₁ = 3`. These nonzero indices
establish commensurability. The rational `relativeIndex A B` divides
`B.relIndex A` by `A.relIndex B`, so the same calculations give

$$
 [S_1:S_2]=\frac{3}{2},\qquad [S_2:S_1]=\frac{2}{3}.
$$

## The denominator and the order of the factors

By [`annihilatorSaturation`](AnnihilatorSaturation.md) the lattices have
a common saturation $T$. For every integer $x$, the multiple $2x$ lies
in $S_1$, so $T=\mathbb Z$. Each character in $D=K(T)$ takes the value
$1$ on every integer. Extensionality therefore gives $D=\{1\}$.

The same theorem identifies $[K_i:D]$ with $[T:S_i]$ and supplies
`annihilatorIndexFormula S₁ S₂ D`. With $T=\mathbb Z$,
`Int.index_zmultiples` gives $[K_1:D]=2$ and $[K_2:D]=3$. Thus

$$
 [K_2:D]^{-1}[K_1:D]=3^{-1}\cdot 2=\frac{2}{3}
 =[S_2:S_1]=[S_1:S_2]^{-1}.
$$

This rank-one example checks the order of the factors in Waldspurger,
§6.3, p. 170, (20). The inverse factor belongs to the annihilator of
$S_2$, in agreement with the correction to p. 171 in *Errata*, §1, p. 1.
The [statement page](AnnihilatorIndex.md#sources) gives the source details.
