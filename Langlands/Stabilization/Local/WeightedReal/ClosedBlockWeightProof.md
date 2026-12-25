# Proof of the closed realization of compact type weights

`closedBlockWeight` proves `ClosedBlockWeightStatement` of
`Langlands.Stabilization.Local.WeightedReal.ClosedBlockWeight` (see
[ClosedBlockWeight](ClosedBlockWeight.md)). The statement is the Hilbert
space step between the compact type expansion of
[KTypeTrace](KTypeTrace.md) and the closed weight hypothesis
`IsClosedWeight` of [SmoothWeightedTrace](SmoothWeightedTrace.md), in the
passage from compact finite tests to smooth tests in Waldspurger, *La
formule des traces locale tordue*, §§2.7 and 5.4. The main observation is
that the assumed ordinary trace expansion already forces the component
maps \(\ell_i\) to separate the vectors of \(V\). With separation, the
equations \(\ell_iy=M_i\ell_ix\) define a closed operator on their maximal
domain. No uniform bound on the block weights \(M_i\) is needed.

## Notation

\(V\) is a complex Hilbert space, \(F\subseteq V\) a subspace and
\((p_i)_{i\in I}\) a block family of linear endomorphisms of \(F\)
(`IsBlockFamily`). Each \(p_i\) is idempotent and \(p_ip_j=0\) for
\(i\neq j\). Every \(x\in F\) is a finite sum \(\sum_{i\in s}p_ix\), and
each block \(V_i=p_iF\) is finite dimensional. The maps
\(\ell_i:V\to V_i\) are bounded with \(\ell_ix=p_ix\) for \(x\in F\), and
\(e_i:V_i\to V\) is the inclusion. For a bounded \(U\) on \(V\),
\(U_i=\ell_iUe_i\) is `actionOnType _ (ℓ i) U`. The hypothesis on the
\(\ell_i\) is the ordinary trace expansion
\(\operatorname{tr}T=\sum_i\operatorname{tr}_{V_i}(T_i)\) for every trace
class \(T\). The \(M_i\) are arbitrary endomorphisms of the blocks.

## Separation of vectors

The private lemma `separates` shows that \(\ell_ix=0\) for all \(i\)
implies \(x=0\). Let \(e:\mathbb C\to V\), \(e(z)=zx\), and
\(q:V\to\mathbb C\), \(q(y)=\langle x,y\rangle\). The rank one operator
\(eq\) factors through the finite-dimensional space \(\mathbb C\).
By `operatorTrace_finite_compression` it is trace class, and its trace is
the trace of \(qe\) on \(\mathbb C\). Since \(qe(z)=\langle x,x\rangle z\),
`operatorTrace_eq_linearMap_trace` evaluates that trace as
\(\langle x,x\rangle\).

On the other hand, every block compression of \(eq\) vanishes, because
\(\ell_i(eq\,y)=\langle x,y\rangle\,\ell_ix=0\). The trace expansion
applied to \(eq\) therefore gives \(\operatorname{tr}(eq)=0\). Hence
\(\langle x,x\rangle=0\) and \(x=0\). Applied to a difference \(x-y\), this
shows that a vector is determined by its components \(\ell_ix\).

## The maximal domain and the closed graph

Let \(D\) be the set of \(x\in V\) for which some \(y\in V\) satisfies
\[
  \ell_i y = M_i\,\ell_i x\qquad\text{for every } i .
\]
This is a submodule, since the equations are linear in the pair
\((x,y)\). By separation the vector \(y\) is unique. The proof defines
\(Wx\) as a chosen such \(y\), and uniqueness makes \(W\) additive and
homogeneous. As a result, \(y=Wx\) holds exactly when \(x\in D\) and all
the equations hold. This is the graph characterization of the statement.

The graph of \(W\) is therefore the intersection over \(i\) of the sets
\(\{(x,y)\in V\times V:\ell_iy=M_i\ell_ix\}\). Each of these is the
equalizer of two continuous maps \(V\times V\to V_i\), so it is closed
(`isClosed_eq`). An intersection of closed sets is closed, which proves
`IsClosedWeight D W`.

## Vectors of \(F\)

The private lemmas `proj_self` and `proj_other` record the two properties
of the components on blocks. For \(v\in V_j\), \(\ell_jv=v\) by
idempotence, and \(\ell_iv=0\) for \(i\neq j\) by \(p_ip_j=0\).

Let \(x\in F\), and choose a finite set \(s\) with
\(x=\sum_{i\in s}p_ix\) (`IsBlockFamily.sum`). The private lemma
`finite_image` takes \(y=\sum_{i\in s}M_i\ell_ix\), which lies in \(F\)
because each block is contained in \(F\). For \(i\in s\), the two
properties give \(\ell_iy=M_i\ell_ix\). For \(i\notin s\), the same
expansion gives
\(\ell_ix=p_ix=\sum_{j\in s}p_ip_jx=0\), so both sides of the equation
vanish. Hence \(x\in D\) and \(Wx=y\in F\). This proves \(F\subseteq D\)
and \(W(F)\subseteq F\).

## The summable domain criterion

Let \(x\in V\) satisfy
\(\sum_i\|M_i\|\,\|\ell_ix\|<\infty\). The private lemma `summable_image`
considers the vectors \(f_i=e_iM_i\ell_ix\in V\). Their norms satisfy
\(\|f_i\|\le\|M_i\|\,\|\ell_ix\|\), because each block carries the norm of
\(V\). Comparison with the summable majorant
(`Summable.of_norm_bounded`, which uses completeness of \(V\)) makes
\((f_i)\) summable, with sum \(y\). The bound
\(\|y\|\le\sum_i\|M_i\|\,\|\ell_ix\|\) comes from `tsum_of_norm_bounded`.

Each \(\ell_i\) is continuous, so it passes through the sum
(`ContinuousLinearMap.map_tsum`). By `proj_other` only the term \(j=i\)
survives, and by `proj_self` it equals \(M_i\ell_ix\). Thus
\(\ell_iy=M_i\ell_ix\) for every \(i\). The graph characterization then
gives \(x\in D\) and \(Wx=y=\sum_ie_iM_i\ell_ix\), with the stated norm
bound. All sums are limits over finite subsets of \(I\).

## The trace identity

Let \(A\) be trace class and \(U\) bounded, with \(Ux\in D\) and
\(Ax=W(Ux)\) for every \(x\in V\). For \(v\in V_i\), the graph equations
applied to \(Uv\) and \(Av=W(Uv)\) give
\[
  \ell_iAv=M_i\,\ell_iUv .
\]
This identifies the block compressions as \(A_i=M_iU_i\), with \(M_i\) on
the left. The ordinary trace expansion applied to \(A\) gives
\[
  \operatorname{tr}A=\sum_i\operatorname{tr}_{V_i}(A_i)
  =\sum_i\operatorname{tr}_{V_i}(M_iU_i).
\]
The summands are by definition `weightedBlock (M i) (actionOnType _ (ℓ i) U)`.
Only \(A\) is assumed to be trace class here, not \(U\).
