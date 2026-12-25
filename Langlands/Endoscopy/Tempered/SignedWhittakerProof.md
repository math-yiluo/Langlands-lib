# Proof of invariance under a signed permutation

`Langlands.Endoscopy.Tempered.signedWhittaker` proves
[`SignedWhittakerStatement`](SignedWhittakerStatement.md) for every finite
index type $I$, every list of labels $d:I\to B$ (repetitions allowed) and
in particular for empty $I$. The argument is a direct computation on pure
tensors and uses no involution law for the twists $T_b$.

## A normal form for one-dimensional lines

The private lemma `dualBasisPoint` treats one space $V$ with a subspace
$L\subseteq V^*$ of dimension one. By `finrank_eq_one_iff'` it has a
nonzero member $\omega$ spanning it, and then some $x$ with
$\omega(x)\neq 0$. With $\ell=\omega$ and $x_0=\omega(x)^{-1}x$ we have
$\ell(x_0)=1$, so writing $f=a\,\ell$ for $f\in L$ gives
$$
f(y)=\ell(y)\,f(x_0)\qquad (f\in L,\ y\in V).
$$

The proof chooses, for every label $b$, a functional $\ell_b\in L_b$ and a
vector $x_b\in V_b$. If $b=d(j)$ for some $j$, they come from
`dualBasisPoint` applied to the hypothesis $\dim L_{d(j)}=1$, and the
displayed identity holds on $L_b$. For a label that does not occur, take
$\ell_b=0$ and $x_b=0$. Since the choice depends on the label and not on
the position, positions with equal labels share $\ell_b$ and $x_b$.

## Factorization of the functional on pure tensors

The private lemma `sliceProduct` is stated for an arbitrary finite family
of spaces $V_j$. Suppose that, for every tuple $a$, position $j$ and
vector $y\in V_j$,
$$
\Omega(\otimes\,a[j\mapsto y])=\ell_j(y)\,\Omega(\otimes\,a[j\mapsto x_j]).
$$
Then for every tuple $y$,
$$
\Omega\Big(\bigotimes_j y_j\Big)=\Big(\prod_j\ell_j(y_j)\Big)\,
\Omega\Big(\bigotimes_j x_j\Big).
$$
The proof inducts on a finite set $S\subseteq I$ with
`Finset.induction_on`, using the tuple equal to $y$ on $S$ and to $x$
off $S$ (`Finset.piecewise`). The empty set gives the tuple $x$ and the
empty product. Inserting $j\notin S$ replaces the $j$-th entry $x_j$ by
$y_j$, which multiplies by $\ell_j(y_j)$ by the hypothesis. Taking
$S=I$ gives the claim; for empty $I$ both sides are
$\Omega(\otimes\,y)=\Omega(\otimes\,x)$, the two tuples being equal.

In `signedWhittaker` the hypothesis of `sliceProduct`, with
$\ell_j=\ell_{d(j)}$ and $x_j=x_{d(j)}$, is the displayed identity of the
previous section applied to the slice
$y\mapsto\Omega(\otimes\,a[j\mapsto y])$. That slice lies in $L_{d(j)}$
by the hypothesis of the statement.

## Effect of the signed permutation

Two linear maps out of the tensor product agree once they agree on pure
tensors (`PiTensorProduct.ext` and `MultilinearMap.ext`). On a pure tensor,
`SignedTensor.action_tprod` from
[`SignedTensorProof`](../Classification/SignedTensorProof.md) shows that
the action places at position $j$ the entry $y_{\sigma^{-1}j}$, transported
along the equality $d(\sigma^{-1}j)=d(j)$ given by `SignedTensor.source` and
then twisted by $T_{d(j)}$ if $\epsilon_j\neq 0$. Applying the factorization
to both sides reduces the goal to
$$
\prod_j\ell_{d(j)}\big(\text{entry}_j\big)=\prod_j\ell_{d(j)}(y_j).
$$

The private lemma `entryFixed` evaluates each factor. After eliminating
the label equality, the entry is either $y_{\sigma^{-1}j}$ itself or
$T_{d(j)}(y_{\sigma^{-1}j})$. In the second case the hypothesis
$\ell\circ T_{d(j)}=\ell$ for members $\ell$ of $L_{d(j)}$, applied to
$\ell_{d(j)}\in L_{d(j)}$, removes the twist. Either way the factor equals
$\ell_{d(\sigma^{-1}j)}(y_{\sigma^{-1}j})$. Reindexing the product along
$\sigma^{-1}$ (`Fintype.prod_equiv`) gives the right side.
