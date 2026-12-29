# The unsigned Jacquet comparison from central translates

`orderedJacquet` proves [the criterion `OrderedJacquetStatement`](OrderedJacquet.md).
Assume `Realizes`, `SmoothTransfer` and `Lifts` for the ordered cuts.
Given a spectral pair of virtual characters, we construct, for each
ambient parabolic $p$, distributions $U_z$ on its Levi indexed by the Weyl
labels $z$. Each $U_z$ transfers the product Jacquet distribution $J_z$
for the ordered pair of parabolics `rows.target p z`. Their sum agrees
with the ambient normalized Jacquet distribution $J_p$ on supported tests.

The proof uses two properties of the hypotheses. The lifts compare traces
only for sufficiently large exponents, so we first show how to recover
the value at zero. The lifts also allow independent choices of matches
at every label, which will let us identify the individual summands.

## Evaluation at zero

For a sequence $f$ on $\mathbb Z$ write $\tau_i f(n)=f(n+i)$.
The submodule `OrderedJacquetProof.recurrent` consists of the sequences
whose translates lie in a common finite-dimensional subspace of
$\mathbb C^{\mathbb Z}$. It is closed under pointwise products because
$\tau_i(fg)=(\tau_i f)(\tau_i g)$ and products of basis elements span
the product of two such spaces. For $c\in\mathbb C^\times$ the translates
of $n\mapsto c^n$ all lie in its span.

Suppose $f$ belongs to this submodule and vanishes for all sufficiently
large natural numbers. In `eq_zero` we pass to the span $V$ of the
translates themselves. Every translate, including each negative shift,
vanishes eventually, and the same holds for every element of $V$ by
linearity. Since $V$ is finite dimensional, there is a single natural
number $N$ at which a finite generating set vanishes. Evaluation at $N$
therefore kills all of $V$. In particular it kills $\tau_{-N} f$, giving
$f(0)=0$.

## Translated traces

Write $L_bh(m)=h(b^{-1}m)$. For an admissible representation $\rho$ and
a test $h$, `Hecke.exists_common_finiteDimensional_fixedVectors` gives a
compact open subgroup whose fixed space $S$ is finite dimensional and
contains the image of $\rho(h)$. For central $b$ and every $i\in\mathbb Z$,
`Hecke.integratedAction_leftTranslate` gives
\[
  \rho(L_{b^i}h)=\rho(b^i)\rho(h).
\]
Centrality preserves $S$, so these operators all have image in $S$.
Let $B_i$ be the restriction of $\rho(L_{b^i}h)$ to $S$, and put
$R_n=\rho(b^n)|_S$ using `fixedCentralEnd`. By
`Character.distribution_eq_subspace` the shift by $i$ of the translated
character sequence is the image of $B_i$ under the linear map
\[
  \operatorname{End}(S)\longrightarrow\mathbb C^{\mathbb Z},\qquad
  A\longmapsto\bigl(\operatorname{tr}(R_n A)\bigr)_{n\in\mathbb Z}.
\]
Its range is finite dimensional, proving `character_mem`.

`levi_mem` applies this argument to the admissible Jacquet modules in
`LocalGroup.Cuts` and extends it by linearity to finite virtual characters.
In `tensor_mem`, `Distribution.TensorProductProof.exists_eq_sum_tensor`
expands any Schwartz–Bruhat test on the product into finitely many tensors.
Both projections of a central element are central. Translation acts
factorwise on each tensor, so evaluating the tensor distribution yields
a finite sum of products of sequences of the preceding kind.

## From the sum to each transfer

Fix a supported test $h$ on the Levi at $p$ and choose any family $k_z$
of matches for it. For the central elements $b,d_z$ and units $\chi_z$
supplied by `Lifts`, `compare` considers the sequence
\[
  n\longmapsto J_p(L_{b^n}h)-\sum_z\chi_z^n J_z(L_{d_z^n}k_z).
\]
It has finite-dimensional translate span by the preceding results. For
our fixed virtual characters, take the intersection of the eventual
matching and trace conditions in `Lifts`. Both terms then expand over
the same finite family of lifted tests. `Realizes` turns orbital matching
on their supported ambient tests into the matching required by
`SpectralPair`, which gives equality term by term. Thus the difference
vanishes eventually. At zero all translates are trivial and all twists
are one, so `eq_zero` gives
\[
  J_p(h)=\sum_z J_z(k_z).
\]

Choose linear maps $T_z$ from `SmoothTransfer` and put $U_z=J_z\circ T_z$.
Taking $k_z=T_z h$ proves the sum formula. Now replace just $T_z h$ by
any test $k$ matching $h$ at that label. The sum is unchanged, and the
terms over the complement of $z$ are identical. Cancellation gives
$U_z(h)=J_z(k)$, precisely [the condition `IsTransfer`](OrderedLevi.md).
