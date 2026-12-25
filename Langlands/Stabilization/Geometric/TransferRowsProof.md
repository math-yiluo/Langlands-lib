# Proof of the geometric transfer identities

`Langlands.Stabilization.Geometric.transferRows` proves
[`TransferRowsStatement`](TransferRows.md), the coordinate form of the
expansions and adjoint relations of J. Arthur, *A stable trace formula I.
General expansions*, §5, equations (5.3)–(5.5), pp. 74–75 and 77–78. The
argument is linear algebra in one part at a time and needs no
finite-dimensionality. It uses the three private lemmas `mapped`,
`evaluate` and `compose` in the namespace `TransferRows`.

For a part $p$ let $A$ = `D.A p` and $B$ = `D.B p` be the two bases of the
space $U_p$ of linear forms on the tests, indexed by `D.gamma p` and
`D.delta p`. Write $e$ for `Function.Embedding.sigmaMk p`, the embedding of
a local index type into the full disjoint union `D.Γ` or `D.ΔE`, and $e_*$
for extension by zero along it (`Finsupp.embDomain`). By definition,
`D.transfer δ` is $e_*$ of the $A$-coordinates of $B_\delta$, for $p$ the
part of $\delta$, and `D.inverse γ` is $e_*$ of the $B$-coordinates of
$A_\gamma$.

**Supports.** The support of $e_*c$ is the image under $e$ of the support
of $c$ (`Finsupp.support_embDomain`). So every index in the support of
`D.transfer δ` has the part of $\delta$ as its first component, and
likewise for `D.inverse γ`. These are the first two conjuncts.

**Reconstruction** (`mapped`). Let $x$ be a vector, $g$ a linear map out
of the space with basis $A$, and $v$ a family on the full index type with
$v_{e(i)} = g(A_i)$ for every $i$. Then
$$
\sum_j \bigl(e_* A^{-1}x\bigr)_j\, v_j = g(x),
$$
where $A^{-1}x$ is the coordinate vector of $x$. Indeed, reindex the
linear combination along $e$ (`Finsupp.linearCombination_embDomain`), pull
$g$ through the finite linear combination and reconstruct $x$ from its
coordinates.

**Expansions** (`evaluate`). Take for $g$ the inclusion of $U_p$ in the
dual of the test space and evaluate the identity of `mapped` at a test $f$;
the sum is the finite sum over the support of $e_*A^{-1}x$. With $x = B_\delta$
and $v$ = `D.invariant` this is the third conjunct, the expansion of
`D.endoscopic δ f`. With the two bases interchanged, $x = A_\gamma$ and
$v$ = `D.endoscopic`, it is the fourth conjunct, the expansion of
`D.invariant γ f`. The condition $v_{e(i)} = g(A_i)$ holds by the
definitions of `invariant` and `endoscopic`.

**Adjoint identities** (`compose`). Take $x = B_k$ and for $g$ the
$B$-coordinate map followed by $e_*$. A family $v$ with
$v_{e(i)} = e_* B^{-1}(A_i)$ then satisfies the hypothesis of `mapped`, and
$g(B_k)$ is the unit vector at $e(k)$. Evaluating the identity of `mapped`
at a full index $j$ gives
$$
\sum_i \bigl(e_* A^{-1}B_k\bigr)_i\, v_i(j) = \mathbf 1_{e(k)}(j).
$$
With the roles $(A, B)$ played by (`D.B p`, `D.A p`) and $v$ = `D.transfer`
this is the fifth conjunct, the product of the inverse rows with the
transfer rows; with (`D.A p`, `D.B p`) and $v$ = `D.inverse` it is the
sixth. In both cases the index $e(k)$ is the given index itself, since an
element of a dependent pair type is the pair of its components.
