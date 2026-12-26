# From orthogonal bases to bounded matrices

`PW.paleyWienerBasis` proves `PW.PaleyWienerBasisStatement` by the
inner product argument of MW IV.1.5 (2)–(9), printed pp. 436–438: the
coefficients of each change-of-basis matrix are ratios of inner products,
bounded by ratios of norms, and the matrices are block diagonal along the
infinitesimal characters. It then applies `PW.paleyWienerChange`, proved
in the module `Langlands.Endoscopy.Archimedean.PaleyWienerChangeProof`.

## Notation

Let `a : D.Coordinates I` and `b : D.Coordinates J` be two systems of
coordinates, with orthogonal bases $(u_i)_{i\in I}$ and $(v_j)_{j\in J}$ of
$V$. Write $c_i$ for the coordinate functional of $u_i$, so that
$v=\sum_i c_i(v)\,u_i$ with finitely many nonzero terms.

## Coefficient bounds

For each $i$, orthogonality of the first basis gives

$$
\langle u_i,v\rangle = \langle u_i,u_i\rangle\, c_i(v)
\qquad (v\in V).
$$

`inner_eq` proves this by checking the two linear maps in $v$ on the
basis $(u_k)$, using that the inner product is linear in its second
argument. Cauchy–Schwarz and $\|u_i\|>0$ then give

$$
|c_i(v)|\le \frac{\|v\|}{\|u_i\|},
$$

which is `repr_le`. The norms of either basis take only finitely many
values, so the ratios $\|v_j\|/\|u_i\|$ form a finite set.
`uniform_bound` takes an upper bound of it and its maximum with zero as
a nonnegative constant $C$ with $|c_i(v_j)|\le C$ for all $i,j$; this
also covers empty index sets.

## Row lengths

If $c_i(v_j)\ne 0$, then $u_i$ and $v_j$ lie in the same block:
otherwise the block orthogonality `Blocks.perp` gives
$\langle u_i,v_j\rangle=0$, while `inner_eq` writes this inner product as
the product of the two nonzero numbers $\langle u_i,u_i\rangle$ and
$c_i(v_j)$. This is `label_eq`. By `card_le`, any finite set of indices
$i$ with a common block $x$ gives linearly independent vectors $u_i$ in
the finite-dimensional subspace $V_x$, so its cardinality is at most
$\dim V_x$, hence at most the uniform bound `Blocks.width`.

## The two matrices

`exists_rows` forms the matrix `A : Rows a.data b.data` whose row $j$ is
supported on the support of the expansion of $v_j$, with entries
$c_i(v_j)$. All indices have the same number of twist variables, so the
dimension condition holds by definition; the size condition follows from
`label_eq`, the row length bound from `card_le` and the entry bound from
`uniform_bound`. Evaluating the linear extension `a.extend f` on $v_j$
gives $\sum_i c_i(v_j) f_i$ by the finite sum formula for
`Module.Basis.constr`, which is the entry of `A.raw f` at $j$. Hence
`b.extend (A.raw f)` and `a.extend f` agree on the second basis, and so
everywhere.

The same construction with the roles exchanged gives `B : Rows b.data
a.data`. Extension from a basis is injective (`extend_injective`), so the
two identities `b.extend ∘ A.raw = a.extend` and `a.extend ∘ B.raw =
b.extend` show that `A.raw` and `B.raw` are inverse to each other on
unrestricted families. `PW.paleyWienerChange` now gives a continuous
linear equivalence `e` of the Paley–Wiener spaces whose underlying map is
`A.raw`, and composing with the identity for `A` yields
`b.extend (b.data.read (e f)) = a.extend (a.data.read f)`.
