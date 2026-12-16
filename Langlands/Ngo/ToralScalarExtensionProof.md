# Extending scalars in the toral algebra and its Weyl invariants

`Langlands.Ngo.toralScalarExtension` proves
[`ToralScalarExtensionStatement`](ToralScalarExtension.md). The split toral
quotient in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.1,
pp. 8–9, and the root product in §1.10, p. 20, motivate this comparison.
The assertion for general coefficient rings follows from the algebraic
argument below.

Let $R\to S$ be a map of commutative rings and write
$A_R=\operatorname{Sym}_R(R\otimes_{\mathbb Z} X)$ for the toral algebra.
For any abelian group $X$, `toralAlgebra_scalarExtension` gives an
$S$-algebra isomorphism

$$
 e:S\otimes_R A_R\longrightarrow A_S,\qquad
 e(s\otimes f)=s\,\mathrm{toralScalarMap}_{R,S}(f).
$$

The tensor product universal property gives this map. To construct its
inverse, send $x\in X$ to $1\otimes\mathrm{toralLinear}_R(x)$, extend
$S$-linearly to $S\otimes_{\mathbb Z}X$, then use the symmetric algebra
universal property. Both composites fix the indicated linear generators.
`toralAlgHom_ext` proves equality on the toral algebras, with
`Algebra.TensorProduct.ext_ring` first reducing the composite on the tensor
product to its restriction along $f\mapsto 1\otimes f$.

## Fixed tensors

For a finite group $G$ acting linearly on an $R$-module $V$ by $a$, let
$i:U=V^G\hookrightarrow V$ be the inclusion. We need injectivity of
$1\otimes i$ and a preimage under this map for every fixed tensor in
$S\otimes_R V$. The proof treats the two hypotheses separately.

* If $S$ is flat over $R$, tensoring preserves injectivity and exactness
  at $V$ in $U\xrightarrow{i}V\xrightarrow{d}\prod_{g\in G}V$, where
  $d(v)_g=a(g)v-v$. Under `TensorProduct.piRight`, coordinate $g$ of the
  tensor of $d$ sends $x$ to $(1\otimes a(g))x-x$, by induction on tensors.
  Fixed tensors therefore lie in the kernel, giving the preimage.
* If $|G|$ is a unit in $R$, choose $c\in R$ with $c|G|=1$.
  Left multiplication permutes $G$, so $c\sum_g a(g)$ takes values in $U$.
  The resulting map $q:V\to U$ satisfies $qi=1_U$. Tensoring this identity
  gives injectivity. For fixed $x$, the tensor $(1\otimes q)x$ maps to
  $c\sum_g(1\otimes a(g))x=c|G|x=x$.

## Restriction to invariants

Apply this argument to the finite Weyl group of the root datum acting on
$A_R$. By `toralScalarMap_action` and induction on tensors, $e$ intertwines
the extended action with the action on $A_S$. Extend `invariantScalarMap`
to an $S$-algebra map $F:S\otimes_R A_R^W\to A_S^W$. On pure tensors, and
hence on the whole domain, its composite with the inclusion into $A_S$
equals $e\circ(1\otimes i)$. This proves injectivity of $F$. For
$b\in A_S^W$, equivariance makes $e^{-1}(b)$ fixed, so the preimage result
above gives a preimage of $b$ under $F$. The resulting equivalence still
sends $1\otimes f$ to `invariantScalarMap` applied to $f$.
