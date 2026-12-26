# Nilpotent descent by integral contraction and exponential shifts

The theorem `splitShell` proves `SplitShellStatement`: for a split
symplectic or split odd special orthogonal group over a nonarchimedean
local field \(F\) of characteristic zero, eventual lattice invariance
and conic vanishing of a sequence of distributions on the Lie algebra
\(Y\) imply the local Howe bounds for the nilpotent cone
\(N=\{x\in Y : x \text{ nilpotent}\}\).

## Public helpers

The module also proves four results used in the proof.

* `adjoint_commutes`: conjugation \(x\mapsto gxg^{-1}\) of the group
  on \(Y\) commutes with multiplication by scalars of \(F\)
  (an instance of `SMulCommClass`).
* `adjoint_add`: conjugation by a group element is additive,
  \(g\cdot(x+y)=g\cdot x+g\cdot y\).
* `closed_nilpotents`: the nilpotent cone \(N\) is closed in \(Y\).
  A nilpotent \(D\times D\) matrix has characteristic polynomial
  \(X^D\), so by Cayley–Hamilton its \(D\)-th power vanishes, where
  \(D\) is the size of the defining matrices. Hence \(N\) is the zero
  set of the continuous map \(x\mapsto x^D\).
* `lieModel_topology`: the additive subgroup `lieModel` of \(Y\),
  consisting of the Lie algebra elements that carry the model lattice
  into itself, is open and compact. Writing \(s_i\) for the diagonal
  entries of the lattice scaling, the linear map
  \(x\mapsto (s_i^{-1}x_{ij}s_j)_{i,j}\) from \(Y\) to the space of
  families of entries is injective, hence a closed embedding of
  finite-dimensional spaces. By `mem_lieModel_iff`, `lieModel` is the
  inverse image of the finite product of copies of the ring of
  integers, which is compact and open.

## Proof of `splitShell`

Apply `shellDescent` with the contracting scalar \(p\), the cone \(N\),
and the subgroup \(L=\) `lieModel` both as the compact open neighborhood
\(A\) of zero and as the translation level. Its hypotheses are that
\(N\) is closed (`closed_nilpotents`), that \(L\) is compact and open
(`lieModel_topology`), the two assumptions of the statement on the
distributions, and the shell averages for \(A=L\).

The shell averages come from `tangentAverage`, applied with the same
\(N\), \(A=L\) and translation level \(L\). The group is locally
compact (`locallyCompact_points`); its action is additive
(`adjoint_add`) and commutes with scalars (`adjoint_commutes`). It
remains to treat each nilpotent \(x\) in the shell
\(L\setminus pL\).

Since the powers of \(p\) tend to zero and the ring of integers is an
open neighborhood of zero, some positive power of \(p\) is integral,
so the valuation of \(p\) is at most one. For a nilpotent \(x\in L\),
`splitNilContraction` then gives a group element \(g\) with
\(p^{-1}\,gxg^{-1}\in L\) and, for each \(r\in L\), elements \(u,y\)
of \(Y\) with \(u-g^{-1}rg\in L\) and \(u=yx-xy\).

Each such commutator \(u\) is an orbit direction at \(x\) in the sense
of `OrbitDirection`. The private lemma `SplitShell.direction` applies
`exponentialDirection` to the inclusion of \(Y\) into the matrix
algebra, the defining representation of the group, and the chart of
`splitExponential`, whose values are the matrix exponentials. The
inclusion intertwines the action with matrix conjugation by
definition. The matrix algebra is given the entrywise supremum norm,
which is submultiplicative over the ultrametric field and makes it a
complete normed algebra.
