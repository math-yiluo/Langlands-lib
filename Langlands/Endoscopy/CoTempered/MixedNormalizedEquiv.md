# The twisted automorphism of the middle term from the induction side

The module `Langlands.Endoscopy.CoTempered.MixedNormalizedEquiv` shows that the value at $0$
of the middle family of the induction side `MixedOperators.Normalized` is a twisted linear
automorphism of the middle term, once the ratio of the two scalar factors has a nonzero
holomorphic limit at $0$. It also records that the mixed normalizer of a family with a single
block is identically $1$.

## Setting

`MixedTransition.Extension δ I π` is an exact sequence
$0\to U\xrightarrow{j}V\xrightarrow{q}W\to 0$ of representations $\delta$, $I$, $\pi$ of a group
$G$ over $\mathbb C$, with $j$ injective, $q$ surjective and $\operatorname{im} j=\ker q$.
For an automorphism $\theta$ of $G$, scalar functions $a,b\colon\mathbb C\to\mathbb C$ and
linear automorphisms $S$ of $U$ and $A$ of $W$, a structure
`n : MixedOperators.Normalized E θ a b S A` (module `Langlands.Endoscopy.CoTempered.MixedOperators`)
consists of families $M(z)$ of endomorphisms of $V$ (`n.middle`) and $D(z)$ of $U$
(`n.diagonal`), weakly holomorphic at $0$ (every $z\mapsto\ell(M(z)v)$ and
$z\mapsto\ell(D(z)x)$, for linear functionals $\ell$, is holomorphic at $0$), such that $M(0)$ is $\theta$-twisted, $q\circ M(0)=A\circ q$, $D(0)=S$, and
$a(z)\,M(z)(j x)=b(z)\,j(D(z)x)$ for every $x\in U$ and every $z\ne 0$ near $0$.

In the induction side of AGIKMS Proposition 4.5.2 (`MixedNormalizedStatement` in
`Langlands.Endoscopy.CoTempered.MixedNormalized`), the factors $a$ and $b$ are the mixed
normalizers at the swapped and at the diagonal representation, and
`MixedSign.normalizer_div_extendsAtZero` (module
`Langlands.Endoscopy.CoTempered.MixedNormalizedRatio`) shows that their ratio extends across
$0$ with value $1$ or $-1$; the result below then applies with that value as $c$.

## Results

- `MixedOperators.Normalized.exists_equiv n hc ha lim`: suppose $c\ne 0$, $a(z)\ne 0$ for
  $z\ne0$ near $0$, and $b/a$ extends holomorphically across $0$ with value $c$
  (`ExtendsAtZero (fun z => b z / a z) c`). Then there is a linear automorphism $\beta$ of $V$
  with $\beta=M(0)$ such that
  $\beta(I(g)x)=I(\theta g)(\beta x)$, $q(\beta x)=A(q x)$ and $\beta(j x)=c\,j(S x)$.
- `MixedSign.normalizer_fin_one`: for a family `X` over `Fin 1`, `MixedSign.normalizer lift ψ μ
  X k A z = 1` for every `A` and `z`.

## Proof

**Action on the submodule.** Let $g$ be the holomorphic extension of $b/a$, with $g(0)=c$.
Fix $x\in U$ and a linear functional $\ell$ on $V$. For $z\ne0$ near $0$ the relation
$a(z)\,M(z)(jx)=b(z)\,j(D(z)x)$ together with $b(z)=g(z)\,a(z)$ and $a(z)\ne0$ gives
$\ell(M(z)(jx))=g(z)\,(\ell\circ j)(D(z)x)$. Both sides are holomorphic at $0$ (weak
holomorphy of $M$ and of $D$, and holomorphy of $g$), so their values at $0$ agree by uniqueness
of limits on the punctured neighbourhood:
$\ell(M(0)(jx))=c\,\ell(j(Sx))$, using $D(0)=S$. Since $\ell$ is arbitrary,
$M(0)(jx)=c\,j(Sx)$.

**Injectivity.** If $M(0)y=0$, then $A(qy)=q(M(0)y)=0$, so $qy=0$ and $y=jx$ by exactness.
Then $c\,j(Sx)=0$; as $c\ne0$ and $j$ and $S$ are injective, $x=0$ and $y=0$.

**Surjectivity.** Given $y\in V$, choose $y'$ with $q y'=A^{-1}(qy)$ by surjectivity of $q$.
Then $q(y-M(0)y')=qy-A(qy')=0$, so $y-M(0)y'=jx$ for some $x$. With
$x'=S^{-1}(c^{-1}x)$ the action on the submodule gives $M(0)(jx')=jx$, hence
$M(0)(y'+jx')=y$.

So $M(0)$ is bijective, and $\beta$ is `LinearEquiv.ofBijective` of it; its twisting property
and the identity on the quotient are the fields `normalized` and `onQuot` of `n`.

**The normalizer for one block.** `MixedSign.normalizer` is the inverse of a product over
`Finset.univ.erase k`. For `Fin 1` this finite set is empty, so the product is $1$ and so is its
inverse.
