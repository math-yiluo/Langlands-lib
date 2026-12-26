# Tangent centralizers under extension of scalars

Module `Langlands.Endoscopy.LieKernel.RegularGenericCentralizer`, namespace
`Langlands.Endoscopy.LieKernel.RegularGenericCentralizer`.

Let $K/k$ be a field extension and $G$ an affine group scheme locally of finite type over $k$,
with tangent Lie algebra $\mathfrak g = \operatorname{Lie} G(k)$ (the additive tangent kernel
`Additive (lieKernel G k)` with the Library's bracket). Write $G_K$ for the base change and
$\iota : K \otimes_k \mathfrak g \cong \operatorname{Lie} G_K(K)$ for the Library's scalar
extension isomorphism `Lie.schemeScalarExtension`. The module shows that the tangent centralizer
of a vector commutes with this extension, and deduces that no root of a maximal torus vanishes on
$x$ when the tangent centralizer of $x$ is the Lie algebra of that torus. The argument is
internal to the module. For background on Cartan subalgebras as centralizers of regular
semisimple elements, in the semisimple characteristic-zero case, see J. E. Humphreys,
*Introduction to Lie Algebras and Representation Theory*, §15.3; A. Borel, *Linear Algebraic
Groups*, 2nd ed., §IV.12, treats the group analogue for regular elements of $G$.

## Scalar extension of the bracket

- `schemeScalarExtension_lie_one_tmul`: $[\iota(1 \otimes x), \iota(1 \otimes y)] =
  \iota(1 \otimes [x, y])$. *Proof.* After `Lie.schemeScalarExtension_one_tmul` both sides are
  images under the Lie-kernel map of $k \to K$, and the Library's
  `Weighted.ContractedAdNilpotence.kernelFieldExtension_lie` states that this map preserves
  brackets.
- `one_tmul_smul`: $c \otimes y = c \cdot (1 \otimes y)$ in $K \otimes_k M$.
- `schemeScalarExtension_lTensor_ad`: $\iota \circ (K \otimes \operatorname{ad} x) =
  \operatorname{ad}(\iota(1 \otimes x)) \circ \iota$ on $K \otimes_k \mathfrak g$. *Proof.*
  Induction on tensors; on $c \otimes y$ both sides are $c \cdot \iota(1 \otimes [x, y])$ by the
  previous two items and $K$-linearity of the bracket.

## The tangent centralizer commutes with extension of scalars

- `mem_of_lie_schemeScalarExtension_eq_zero`: let $W$ be a $K$-subspace of
  $\operatorname{Lie} G_K(K)$ containing $\iota(1 \otimes y)$ for every $y \in \mathfrak g$ with
  $[x, y] = 0$. Then every $w$ with $[\iota(1 \otimes x), w] = 0$ lies in $W$. *Proof.* Write
  $w = \iota(z)$ with $z \in K \otimes_k \mathfrak g$ ($\iota$ is bijective). By the previous
  item and injectivity of $\iota$, $(K \otimes \operatorname{ad} x)(z) = 0$. Since $K$ is flat
  over $k$, tensoring the exact sequence $0 \to \ker \operatorname{ad} x \to \mathfrak g \to
  \mathfrak g$ with $K$ stays exact (`Module.Flat.lTensor_exact`), so $z$ is the image of some
  $u \in K \otimes_k \ker \operatorname{ad} x$. By induction on $u$, $\iota$ of the image of $u$
  lies in $W$: on $c \otimes y$ it is $c \cdot \iota(1 \otimes y) \in W$.

## No root vanishes on an element with toral centralizer

Let $S$ be a commutative affine group scheme locally of finite type over $k$ and
$t : S \to G$ a homomorphism, with base change $t_K : S_K \to G_K$. Weight spaces are the
Library's `weightSpace`, the vectors on which $S_K$ acts by a given character through the adjoint
action.

- `mem_weightSpace_zero_of_lie_eq_zero`: suppose the tangent centralizer
  `elementCentralizerLie G x` is contained in the image of $dt : \operatorname{Lie} S(k) \to
  \mathfrak g$. Then every $w \in \operatorname{Lie} G_K(K)$ with $[\iota(1 \otimes x), w] = 0$ has
  weight $0$ for $t_K$. *Proof.* Apply the previous item with $W$ the weight-$0$ space. If
  $[x, y] = 0$ then $y$ lies in the tangent centralizer
  (`mem_elementCentralizerLie_of_lie_eq_zero`), so $y = dt(u)$, and
  $\iota(1 \otimes dt(u)) = dt_K(\iota(1 \otimes u))$ (`Lie.schemeScalarExtension_target`). The
  image of $t_K$ centralizes every vector of $dt_K(\operatorname{Lie} S_K(K))$
  (`range_le_elementCentralizer_target`), which is weight $0$
  (`range_le_elementCentralizer_iff_weightSpace_zero`).
- `eq_zero_of_mem_weightSpace_zero`: for a split torus $T$ and a homomorphism $i : T \to H$, a
  vector lying in the weight spaces of both $0$ and a character $\chi \neq 0$ is zero. *Proof.*
  The weight spaces of a split torus form an internal direct sum
  (`isInternal_weightSpace_of_isSplitTorus`), so distinct weight spaces are disjoint.
- `eq_zero_of_mem_weightSpace_of_lie_eq_zero`: under the hypothesis of
  `mem_weightSpace_zero_of_lie_eq_zero`, and if $S_K$ is split, then for every character
  $\chi \neq 0$ of $S_K$, a vector $w$ of weight $\chi$ with $[\iota(1 \otimes x), w] = 0$ is
  zero. *Proof.* Combine the two previous items.

The last item is meant for a root $\chi$ of a maximal torus $S$ that splits over $K$. For a
nonzero root vector $w$ of weight $\chi$ one has $[\iota(1 \otimes dt(v)), w] = d\chi(v)\, w$, the
differentiated adjoint action of the torus; this module does not prove that formula. Given it,
the last item says that $d\chi(v) \neq 0$ for every root $\chi$ whenever the tangent centralizer
of $dt(v)$ is the image of $dt$.
