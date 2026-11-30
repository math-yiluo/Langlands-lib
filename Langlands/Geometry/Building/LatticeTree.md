# The tree of homothety classes of lattices in \(F^2\)

This module proves the lattice side of the Bruhat–Tits tree of
\(\mathrm{GL}_2\): for a nonarchimedean local field \(F\), the homothety
classes of \(\mathcal O_F\)-lattices in \(F^2\), with \([L]\) and \([L']\)
adjacent when \(\mathfrak m L\subsetneq L'\subsetneq L\), form a tree in which
every vertex has \(q+1\) neighbours (\(q\) the order of the residue field).
It also proves the facts about the action of \(\mathrm{GL}_2(F)\) on lattices
that are needed to compare this tree with the building: two lattices have the
same homothety class exactly when they have the same stabilizer in
\(\mathrm{GL}_2(F)\), the stabilizer of \(\mathcal O_F^2\) is
\(\mathrm{GL}_2(\mathcal O_F)\), and \(\mathrm{GL}_2(F)\) is transitive on
lattices and on adjacent pairs. The module
[`GeneralLinearTreeStatement`](GeneralLinearTreeStatement.md) states the
comparison with Kaletha–Prasad building data; this module does not mention
buildings.

All declarations are in the namespace
`Langlands.Geometry.Building.LatticeTree`.

## Setting

`F` is a field with `ValuativeRel F`, `TopologicalSpace F` and
`IsNonarchimedeanLocalField F`. Its valuation ring `𝒪[F]` is then a discrete
valuation ring with finite residue field `𝓀[F]`; `𝔪` denotes the maximal
ideal of `𝒪[F]` (a local notation of the file) and \(q\) is `Nat.card 𝓀[F]`.
Vectors are columns `Fin 2 → F`, and \(g\in\mathrm{GL}_2(F)\) acts on
`𝒪[F]`-submodules by `glImage F (Fin 2) g`, the image under
\(v\mapsto gv\). Lattices, their classes and the actions of
\(\mathrm{GL}_2(F)\) on them are those of
[`LatticeHomothetyClasses`](LatticeHomothetyClasses.md):
`ValuationRingLattice F (Fin 2)`, `LatticeClass F (Fin 2)`,
`LatticeClass.mk`. Many statements are made for submodules `L` together
with a proof of `L.IsLattice F` (Mathlib's notion: finitely generated over
`𝒪[F]` and spanning `F²` over `F`); `cls L hL` is then the class of the
lattice `⟨L, hL⟩`.

## Definitions

- `unif F`: a generator of `𝔪`, chosen with
  `IsDiscreteValuationRing.exists_irreducible`; `unifF F` is the same element as
  a unit of `F`. The proofs use it to write \(\mathfrak m N=\varpi N\)
  (`maximalIdeal_smul`) and every homothety \(a\in F^\times\) as a power of
  \(\varpi\) times a unit of `𝒪[F]` (`exists_units_smul_eq_zpow`).
- `std F`: the standard lattice \(\mathcal O_F^2=\{v : v_0,v_1\in\mathcal O_F\}\);
  `stdLattice F` is the same lattice as a `ValuationRingLattice F (Fin 2)`.
- `incl F : (Fin 2 → 𝒪[F]) →ₗ (Fin 2 → F)` and
  `red F : (Fin 2 → 𝒪[F]) →ₗ (Fin 2 → 𝓀[F])`: inclusion and coordinatewise
  reduction modulo \(\mathfrak m\).
- `theta F A`: the reduction of an `𝒪[F]`-submodule \(A\subseteq F^2\), the
  `𝓀[F]`-span of the reductions of the vectors of \(A\cap\mathcal O_F^2\);
  `thetaInv F W`: the vectors of \(\mathcal O_F^2\) whose reduction lies in a
  subspace \(W\subseteq\mathcal k_F^2\).
- `std₁ F`: the lattice \(\mathcal O_F\oplus\mathfrak m\), that is,
  `thetaInv` of the kernel of the second coordinate.
- `between F L`: the `𝒪[F]`-submodules \(A\) with
  \(\mathfrak m L\subsetneq A\subsetneq L\).
- `LatticeAdj F X Y`: there are lattices \(L,L'\) with \(X=[L]\), \(Y=[L']\),
  \(\mathfrak m L\subsetneq L'\subsetneq L\).
- `latticeGraph F`: the simple graph on `LatticeClass F (Fin 2)` with adjacency
  `LatticeAdj F`. Symmetry: if \(\mathfrak m L\subsetneq L'\subsetneq L\) then
  \(\mathfrak m L'\subsetneq \varpi L\subsetneq L'\) (`latticeAdj_symm`).
  Irreflexivity: two homothetic lattices contained in \(L\) and not in
  \(\mathfrak m L\) are equal (`normalized_eq`), which rules out
  \([L']=[L]\) (`latticeAdj_irrefl`).
- `glO F : GL (Fin 2) 𝒪[F] →* GL (Fin 2) F`: the map induced by
  `algebraMap 𝒪[F] F`.
- `swapO F`: the coordinate swap in `GL (Fin 2) 𝒪[F]`.
- `uniformizerInt F`: the element `Langlands.LocalField.uniformizer F` of
  order one (from `Langlands.LocalField.ResidueNormalization`) as an element
  of `𝒪[F]`.

## Main results

- `latticeGraph_isTree : (latticeGraph F).IsTree`. Serre, *Trees*, Chapter II,
  §1.1, Theorem 1.
- `encard_neighborSet (X) : ((latticeGraph F).neighborSet X).encard = Nat.card 𝓀[F] + 1`.
  Serre, Chapter II, §1.1, "Projective lines": the edges at a vertex
  correspond to the points of \(\mathbf P^1(k)\).
- `mk_eq_mk_iff_stabilizer_eq`: for lattices \(L,M\),
  \([L]=[M]\) if and only if
  `MulAction.stabilizer (GL (Fin 2) F) L = MulAction.stabilizer (GL (Fin 2) F) M`.
  The stronger `mk_eq_mk_of_stabilizer_le` needs only
  \(\mathrm{Stab}(L)\subseteq\mathrm{Stab}(M)\).
- `smul_stdLattice_eq_iff (k) : k • stdLattice F = stdLattice F ↔ k ∈ (glO F).range`;
  in matrix terms, `glImage_std_eq_iff`: \(g\mathcal O_F^2=\mathcal O_F^2\)
  exactly when the entries of \(g\) and \(g^{-1}\) are integral.
- `exists_smul_stdLattice (L) : ∃ g, g • stdLattice F = L`.
- `exists_smul_eq_of_lt`: if \(\mathfrak m L\subsetneq L'\subsetneq L\),
  \(\varpi\) is irreducible in `𝒪[F]` and \(\delta\in\mathrm{GL}_2(F)\) has
  matrix \(\mathrm{diag}(1,\varpi)\), then some \(g\) has
  \(g\mathcal O_F^2=L\) and \(g\delta\mathcal O_F^2=L'\).
- `maximalIdeal_smul_lt_smul_stdLattice` and `smul_stdLattice_lt`: for the same
  \(\delta\), \(\mathfrak m\mathcal O_F^2\subsetneq\delta\mathcal O_F^2\subsetneq\mathcal O_F^2\);
  `glImage_diagonal_std`: \(\delta\mathcal O_F^2=\mathcal O_F\oplus\mathfrak m\).
- `latticeAdj_smul` and `latticeGraph_adj_smul_iff`: \(g\in\mathrm{GL}_2(F)\)
  preserves adjacency in both directions.
- `mem_stdLattice`: \(v\in\mathcal O_F^2\) if and only if both coordinates of
  \(v\) lie in `𝒪[F]`; `stdLattice_carrier`: the carrier of `stdLattice F` is
  `std F`.
- `uniformizerInt_irreducible : Irreducible (uniformizerInt F)`, so the
  results above apply to \(\varpi=\)`Langlands.LocalField.uniformizer F`.

## Proofs

**Lattices are translates of \(\mathcal O_F^2\)** (`exists_glImage_std`). A
lattice \(L\) is free of rank two (`Submodule.IsLattice.finrank_of_pi`); the
matrix of an `𝒪[F]`-basis of \(L\) (`GroupScheme.GeneralLinear.latticeMatrix`
from `Langlands.GroupScheme.IntegralModel.GeneralLinearLatticeProof`) is in
\(\mathrm{GL}_2(F)\) and carries \(\mathcal O_F^2\) to \(L\). As a consequence
some \(\varpi^n L\) lies in \(\mathcal O_F^2\) and some \(\varpi^n\mathcal O_F^2\)
lies in \(L\) (bounding the valuations of the matrix entries).

**Normalized representatives** (`exists_normalized`, `normalized_eq`). For
lattices \(M,L\) there is \(n\in\mathbb Z\) with \(\varpi^nM\subseteq L\) and
\(\varpi^nM\not\subseteq\mathfrak m L\): take the least \(n\) with
\(\varpi^nM\subseteq L\), which exists because \(\varpi^nM\subseteq L\) bounds
\(n\) below by Nakayama's lemma (`lattice_not_le_unifF_smul`). Such a
representative is unique in its class. This is condition (ii) of Serre,
Chapter II, §1.1.

**Length two** (`length_two_std`, `length_two`). If
\(\mathfrak m L\subseteq A\subseteq B\subseteq L\), then \(A=\mathfrak m L\),
\(A=B\) or \(B=L\). For \(L=\mathcal O_F^2\), `theta` is strictly monotone on
submodules between \(\mathfrak m\mathcal O_F^2\) and \(\mathcal O_F^2\)
(`le_of_theta_le`), and a chain of three strict inclusions would give a chain
of subspaces of \(\mathcal k_F^2\) of four distinct dimensions. A general
lattice is \(L=g\mathcal O_F^2\) for some \(g\in\mathrm{GL}_2(F)\)
(`exists_glImage_std`), and \(g\) carries the chains between
\(\mathfrak m\mathcal O_F^2\) and \(\mathcal O_F^2\) to those between
\(\mathfrak m L\) and \(L\).

**Connectedness** (`latticeGraph_connected`). For a lattice
\(M\subseteq\mathcal O_F^2\), the lattices \(M+\varpi^k\mathcal O_F^2\)
(\(k=0,1,\dots\)) start at \(\mathcal O_F^2\) and equal \(M\) for large \(k\).
Each satisfies \(\mathfrak m(M+\varpi^k\mathcal O_F^2)\subseteq
M+\varpi^{k+1}\mathcal O_F^2\subseteq M+\varpi^k\mathcal O_F^2\), so
consecutive classes are equal or adjacent (`cls_eq_or_adj`): if
\(\mathfrak m L\subseteq L'\subseteq L\) and \(L'\) is one of the endpoints
\(L\) or \(\mathfrak m L\), then \([L']=[L]\); otherwise both inclusions are
strict and \([L]\), \([L']\) are adjacent.
Every class has a representative inside \(\mathcal O_F^2\).

**Acyclicity** (`latticeGraph_isAcyclic`). By Mathlib's
`SimpleGraph.isAcyclic_iff_forall_adj_isBridge` it suffices that every edge
\([L]\)–\([L']\), \(\mathfrak m L\subsetneq L'\subsetneq L\), lies on every walk
between its ends. `Side L L' Z` holds when the normalized representative of
\(Z\) relative to \(L\) lies in \(L'\). It is false at \([L]\) and true at
\([L']\). If an edge has its two ends on different sides, it is the edge
\([L]\)–\([L']\) (`eq_of_adj_of_side`): normalize the edge relative to \(L\)
(`exists_normalized_pair`) to get \(\mathfrak m P\subseteq P'\subseteq P\subseteq L\)
with \(P'\not\subseteq\mathfrak m L\), \(P'\subseteq L'\) and
\(P\not\subseteq L'\). Two applications of length two (to
\(P'+\mathfrak m L\subseteq P+\mathfrak m L\subseteq L\), then to
\(P'\subseteq L'\subseteq L\)) give \(P=L\) and \(P'=L'\) (`eq_of_crossing`).
A walk from \([L]\) to \([L']\) changes side somewhere, so it uses the edge
(`mem_edges_of_side`). Serre argues instead by induction on paths without
backtracking.

**Degree \(q+1\)** (`encard_neighborSet`). The neighbours of \([L]\) are in
bijection with `between F L` (`encard_neighborSet_cls`): each neighbour has
exactly one representative strictly between \(\mathfrak m L\) and \(L\), by
uniqueness of normalized representatives. `between F L` is the image of
`between F (std F)` under any \(g\) with \(g\mathcal O_F^2=L\)
(`between_glImage`). On `between F (std F)`, `theta` is injective, with image
the subspaces of \(\mathcal k_F^2\) other than \(0\) and
\(\mathcal k_F^2\), which are the lines (`theta_image_between`,
`ne_bot_ne_top_iff_finrank_eq_one`), and `thetaInv` is its inverse. Mathlib's
`Projectivization.equivSubmodule` and `Projectivization.card_of_finrank_two`
count the lines: there are \(q+1\).

**Stabilizers** (`mk_eq_mk_of_stabilizer_le`, `stabilizer_eq_of_mk_eq`).
Homothetic lattices have the same stabilizer because \(g(aL)=a(gL)\). For the
converse, choose \(g\in\mathrm{GL}_2(F)\) with \(g\mathcal O_F^2=L\)
(`exists_glImage_std`). Then
\(g\,\mathrm{GL}_2(\mathcal O_F)\,g^{-1}\) stabilizes \(L\), hence \(M\), so
\(g^{-1}M\) is stable under \(\mathrm{GL}_2(\mathcal O_F)\). The key lemma
`eq_std_of_glO_stable` says that a \(\mathrm{GL}_2(\mathcal O_F)\)-stable
submodule \(N\subseteq\mathcal O_F^2\) with \(N\not\subseteq\mathfrak m\mathcal O_F^2\)
is \(\mathcal O_F^2\). A vector of \(N\) with nonzero reduction has a unit
coordinate, so it is the first column of a matrix in
\(\mathrm{GL}_2(\mathcal O_F)\) (`exists_mulVec_single_eq`). Hence
\(e_0\in N\), and \(e_1\in N\) by the swap. Applied to the normalized
representative of \(g^{-1}M\) relative to \(\mathcal O_F^2\), this gives
\([g^{-1}M]=[\mathcal O_F^2]\), so \([M]=[L]\).

**Stabilizer of \(\mathcal O_F^2\)** (`glImage_std_eq_iff_mem_range`).
\(g\mathcal O_F^2\subseteq\mathcal O_F^2\) exactly when the entries of \(g\)
are integral (apply \(g\) to the standard basis vectors). So
\(g\mathcal O_F^2=\mathcal O_F^2\) exactly when \(g\) and \(g^{-1}\) have integral
entries, that is, when \(g\) comes from `GL (Fin 2) 𝒪[F]`.

**Edges are conjugate** (`exists_glO_std₁`, `exists_glImage_std_std₁`). Every
\(A\) in `between F (std F)` is \(k(\mathcal O_F\oplus\mathfrak m)\) for some
\(k\in\mathrm{GL}_2(\mathcal O_F)\). Pick \(v\in A\setminus\mathfrak m\mathcal O_F^2\)
and \(k\) with first column \(v\). Then \(k(\mathcal O_F\oplus\mathfrak m)\) lies
in `between F (std F)` and in \(A\), so it equals \(A\) by length two. For a general
lattice \(L=h\mathcal O_F^2\) take \(g=hk\). With \(\varpi\) a generator of
\(\mathfrak m\), \(\mathrm{diag}(1,\varpi)\mathcal O_F^2=\mathcal O_F\oplus\mathfrak m\)
(`glImage_diagonal_std`), which gives `exists_smul_eq_of_lt`.

**The order-one uniformizer** (`uniformizerInt_irreducible`). An element
\(z\in\mathcal O_F\) lies in \(\mathfrak m\) exactly when its order
(`Langlands.FML.ord F`, from `Langlands.LocalFactor.FML.Valuation`) is
positive, hence at least \(1\), the order of `LocalField.uniformizer F`
(`Langlands.LocalField.ord_uniformizer`). So \(\mathfrak m\) is the ideal generated by
`uniformizerInt F`, and `IsDiscreteValuationRing.irreducible_iff_uniformizer`
gives irreducibility.

## Sources

- J.-P. Serre, *Trees* (Springer, 1980), Chapter II, §1.1. "The class of a
  lattice" and "The distance between two classes" (printed pp. 69–70) define
  the classes, their distance and the normalized representative. Theorem 1
  (printed p. 70) proves that the graph is a tree, where classes are adjacent
  when they have representatives \(L'\subseteq L\) with \(L/L'\cong k\); for
  lattices in a plane this is the condition
  \(\mathfrak m L\subsetneq L'\subsetneq L\) used here. "Projective lines"
  (printed p. 72) counts the \(q+1\) edges at a vertex.
- T. Kaletha and G. Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  15.1.23 (printed p. 521): the vertices of the building of \(\mathrm{GL}(X)\)
  are the homothety classes of lattices. Proposition 15.1.31 (printed p. 523)
  and 15.1.33 (printed p. 524) identify the stabilizer of a lattice with the
  parahoric subgroup of its vertex. The stabilizer results above are the
  lattice-side facts behind this identification for \(\mathrm{GL}_2\).
