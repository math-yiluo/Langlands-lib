# Orthogonal bases and the Paley–Wiener topology

`PW.PaleyWienerBasisStatement` describes the independence of distribution
coordinates used in MW IV.1.5 and IV.2.2. It applies at one fixed Levi after
choosing orthonormal coordinates on the space of twist parameters.

Let $V$ be a complex inner product space. `PW.Blocks X V` specifies mutually
orthogonal subspaces $V_x$ indexed by $x\in X$, each finite dimensional
with dimension bounded by a common natural number. It gives each block
a nonnegative real size and fixes the number $n$ of twist variables for
the whole space. In the elliptic application the $V_x$ are infinitesimal
character subspaces and the size of $x$ is the norm of its parameter.

A system `a` of `Blocks.Coordinates` consists of an orthogonal algebraic
basis $(u_i)_{i\in I}$, an assignment of each vector to a block containing
it, and the condition that the norms of these vectors take finitely many
values. This allows the normalizations of the two bases in IV.1.5 and the
orthonormal bases chosen in IV.2.2. The Paley–Wiener datum `a.data` uses
the size of the assigned block at each index. For any family $f$ of
functions on $\mathbb C^n$, `a.extend f` is the unique complex linear map
on $V$ taking $u_i$ to $f_i$.

Given any two such systems $a,b$, the statement asserts that there is
a complex linear homeomorphism of the associated Paley–Wiener spaces
which preserves this extension on every vector in $V$. Thus, at a basis
vector $v_j$ of $b$, the new entry is exactly the linear combination of
$f_i$ specified by the expansion of $v_j$ in the first basis.

This formulation abstracts the change of basis argument from Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016),
IV.1.5 (2)–(9), printed pp. 435–438, and the application in IV.2.2,
p. 445. The hypotheses include the existence of both bases and the block
and norm information. Identifying concrete bases of elliptic distributions
requires those representation-theoretic results. The registered source is
`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
