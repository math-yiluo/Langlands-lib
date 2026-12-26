# Weight calculation of a centralizer bound

`skewRank` applies `skewTriple` with transpose and the matrix trace to
obtain a triple $x,h,f$ inside $V$. Its hypotheses hold because
transpose reverses products and is an involution, and the trace is
symmetric, vanishes on nilpotent matrices and pairs nondegenerately. Work first on the defining space.
`sl2Weights` gives an internal direct sum of the integral weight spaces
of $h$. Collect bases to obtain $hP=PD$, where $D$ is diagonal with
entries $w_i$. Each weight basis embeds into the full index set with its
weight unchanged. By `sl2Kernel`, the dimensions at weights zero and one
sum to $\dim\ker x>1$. Choosing two distinct indices from the disjoint
union of those bases gives two distinct indices of weight zero or one.
The matrix $B=P^t b P$ is invertible and satisfies $DB+BD=0$. A nonzero
entry in each row therefore provides an opposite for every weight.

Next regard $V$ as a Lie subalgebra. The adjoint operators of the triple
satisfy the same relations, with $\operatorname{ad}(x)$ nilpotent by
restriction from the matrix algebra. Applying `sl2Kernel` here shows that
the sum $S$ of the adjoint weight spaces zero and one has dimension at
most $c$. The kernel of the adjoint operator is exactly the kernel of the
commutator into the ambient matrix space.

Choose $\varepsilon=\pm1$ with $b^t=\varepsilon b$, taking $-1$ when
$b^t=-b$. Put $Q=P^t b$. For $K=E_{ij}-\varepsilon E_{ji}$ one has
$\varepsilon K^t=-K$ and $DK+KD=(w_i+w_j)K$. Hence $PKQ$ belongs to
$V$ and is an adjoint weight vector of weight $w_i+w_j$, allowing the
zero vector. Here $Qh=-DQ$ gives the second term in the commutator.
Thus the map $S\to M_d$ given by $y\mapsto P^{-1}yQ^{-1}$ has all the
matrices required by `WeightPairs.bound` in its image. Combining this upper bound
on the number of ordered pairs with `WeightPairs.count` and $\dim S\le c$
gives both inequalities.

Two of these steps are public in the namespace
`Langlands.Endoscopy.Generic.SkewRank` for other proofs:

- `diagonalize`: if $e,h,f$ are square matrices over a field of
  characteristic zero with $e$ nilpotent, $[e,f]=h$, $[h,e]=2e$,
  $[h,f]=-2f$ and $\dim\ker e>1$, then there are an invertible $P$ and
  integers $w_i$ with $hP=P\operatorname{diag}(w_i)$, for every integer $j$
  an embedding of $\{0,\dots,\dim W_j-1\}$ into the index set whose
  images all have weight $j$, where $W_j$ is the eigenspace of $h$ for
  $j$, and two distinct indices of weight zero or one;
- `weights`: with $b$ and $V$ as in `SkewRankStatement`, $b^t=\varepsilon b$
  for $\varepsilon=\pm1$, a nilpotent $x\in V$ with $\dim\ker x>1$ and
  $h,f$ skew for $b$ with the triple relations above, there is a weight
  function $w$ with an opposite for every index, two distinct indices of
  weight zero or one and the eigenspace embeddings of `diagonalize`,
  such that the ordered pairs satisfying `WeightPairs.Good` for
  $\varepsilon$ and $w$ number at most $2c$.
