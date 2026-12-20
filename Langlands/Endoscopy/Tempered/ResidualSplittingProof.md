# Proof of the finite splitting after restriction

The theorem `Langlands.Endoscopy.Tempered.residualSplitting` proves
`Langlands.Endoscopy.Tempered.ResidualSplittingStatement` in all universes `g` and `v`. The
statement is the representation-theoretic step of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Remark 1.6.2 (pp. 22–23) and
Remark D.2.2 (p. 182): if $H$ is an open normal subgroup of finite index in a topological group
$G$ and $\pi$ is an irreducible admissible complex representation of $G$ on $V$, then
$\pi|_H$ is admissible and admits a `Splitting.{g,v,v,0}`, a finite family, indexed by a type
in `Type 0`, of irreducible admissible representations of $H$ on spaces in the universe of $V$,
with $H$-equivariant inclusions $i_a$ and projections $p_a$ satisfying
$p_a i_a = 1$, $p_a i_b = 0$ for $a \ne b$ and $\sum_a i_a p_a = 1$.

The hypothesis `IsTopologicalGroup G` of the statement is not used.

## Admissibility of the restriction

`ResidualSplitting.isAdmissible_comp_subtype_of_isOpen` shows that the restriction
$\pi|_N$ of an admissible representation to an open subgroup $N$ is admissible, in the sense of
`Langlands.IsAdmissible` (smooth, with finite-dimensional fixed vectors for every open
subgroup).

* Smoothness: if an open subgroup $K$ of $G$ fixes $v$, then its preimage $K \cap N$ in $N$
  is open and fixes $v$.
* Finiteness: an open subgroup $K$ of $N$ has image open in $G$, because the inclusion of the
  open subgroup $N$ is an open embedding. The fixed vectors of $K$ in $\pi|_N$ are the fixed
  vectors of this image in $\pi$. The inclusion of the first space into the second is an
  injective linear map into a finite-dimensional space.

## Clifford decomposition into an independent finite family

Let $N = H$ and write $\rho = \pi|_N$. `ResidualSplitting.exists_iSupIndep_atoms` produces
$n \in \mathbb N$ and subrepresentations $W_0, \dots, W_{n-1}$ of $\rho$ that are atoms of the
subrepresentation lattice, are independent (`iSupIndep`) and have supremum $\top$. The steps:

1. By `FiniteIndexRestriction.finite_asModule` and
   `FiniteIndexRestriction.isSemisimpleModule_asModule` (Clifford's argument), the module
   $\rho$ over the group algebra $\mathbb C[N]$ is finitely generated and semisimple.
2. Mathlib's `IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top` gives an independent set
   $s$ of simple submodules with supremum $\top$.
3. A finitely generated semisimple module is Noetherian, so its submodule lattice satisfies the
   ascending chain condition. An independent set in such a lattice is finite
   (`WellFoundedGT.finite_of_sSupIndep`). The set $s$ is enumerated by `Fin (Nat.card s)`.
4. The order isomorphism `Subrepresentation.subrepresentationSubmoduleOrderIso` between
   subrepresentations of $\rho$ and $\mathbb C[N]$-submodules carries independence, suprema
   and atoms (simple submodules are the atoms) to the subrepresentation lattice.

Each $W_a$ is irreducible by `FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom`
and admissible by `BaseChange.isAdmissible_subrepresentation_restrict`, which applies because
$H$ is open and $\pi$ is admissible.

## The splitting

`ResidualSplitting.splittingOfIndependent` builds a `Splitting.{g,v,v,0}` of a representation
$\rho$ from such a family indexed by `Fin n`. The summands are the representations
$W_a$ on the subspaces themselves.

* For each $a$, let $C_a = \sup_{b \ne a} W_b$ (`ResidualSplitting.others`). By independence,
  $W_a \cap C_a = 0$. By `iSup_split_single`, $W_a + C_a$ is the supremum of all the $W_b$,
  hence the whole space. Since the subrepresentation lattice operations are those of the
  underlying subspaces, $W_a$ and $C_a$ are complementary subspaces
  (`ResidualSplitting.isCompl_others`).
* The inclusion $i_a$ is the inclusion of the subspace $W_a$. The projection $p_a$ is Mathlib's
  `Submodule.projectionOnto` onto $W_a$ along $C_a$ (`ResidualSplitting.projOnto`).
* Equivariance of $p_a$ (`ResidualSplitting.projOnto_apply_rho`): write $x = y + (x - y)$ with
  $y = p_a x \in W_a$ and $x - y \in C_a$. Both $W_a$ and $C_a$ are invariant, so
  $\rho(h)x = \rho(h)y + \rho(h)(x-y)$ is again the decomposition of $\rho(h)x$, and
  $p_a(\rho(h)x) = \rho(h)\,p_a(x)$.
* $p_a i_a = 1$ because $p_a$ is the identity on $W_a$. For $b \ne a$, $W_b \le C_a$, so
  $p_a i_b = 0$.
* $\sum_a i_a p_a = 1$: the linear map $T = \sum_a i_a p_a$ is the identity on each $W_b$ by the
  two previous identities. Its equalizer with the identity is a subspace containing every
  $W_b$, and the supremum of the subspaces $W_b$ is the whole space.

## The theorem

`residualSplitting` combines the two parts: given $G$, $H$, $\pi$ with
$\pi$ admissible and irreducible, the first conclusion is
`isAdmissible_comp_subtype_of_isOpen` applied to the open subgroup $H$. The second applies
`splittingOfIndependent` to the family from `exists_iSupIndep_atoms`, which uses that $H$ is normal
of finite index.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
