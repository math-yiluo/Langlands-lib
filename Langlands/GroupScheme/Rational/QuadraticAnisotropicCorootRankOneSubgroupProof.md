# Rank-one subgroups through coroots of anisotropic quadratic tori

`quadraticAnisotropicCorootRankOneSubgroup` proves
`QuadraticAnisotropicCorootRankOneSubgroupStatement`. Given the specified
endomorphism `π` of `T`, it factors `π ≫ i` through a closed simply connected,
absolutely almost simple subgroup of `G` with Tits index of inner type `A_1`.

Write `α = P.root j` for the root whose coroot occurs in `π_L`. The lemma
`exists_rootCentralizer_derived` chooses a cocharacter of `T_L` on which exactly
`α` and `−α` vanish among the roots. The quadratic involution negates the
cocharacter and preserves its centralizer. The centralizer descends to a closed
subgroup `M` of `G`. Its derived subgroup `D` is simply connected by the theorem
on derived subgroups of split-torus centralizers applied over `L`, followed by
descent of simple connectedness.

The intersection of `T_L` with `D_L` is a split maximal torus of `D_L`. The roots
of `M_L` restrict bijectively to the roots on this torus, giving an opposite
pair by `exists_splitMaximalTorus_roots_eq_pair_derived`.
`exists_factor_coroot_component` puts the ambient coroot in `D_L` by comparing
it with the coroot of `M_L`. Since `π_L = χ ≫ P.coroot j`, the resulting
factorization of `π_L ≫ i_L` through `D_L` descends by faithful flatness.

To prove absolute almost simplicity, the proof extends `D_L` and its split
maximal torus to an algebraic closure of `L`. Base change preserves the pair
of opposite roots. The rational root span is the line spanned by either root,
since that root is nonzero in the rationalized character lattice. Every
nonzero subspace of the line is the whole line, so the root pairing is
irreducible. `isAlmostSimple_of_isIrreducible` gives almost simplicity
over the algebraic closure. The field-extension lemmas descend the required
almost simplicity over `L` and absolute almost simplicity over `F`.

For the inner type, `titsIndexExistence` gives Tits index data of `D` over `F`.
An embedding of `L` into `SeparableClosure F` lets
`TitsIndexData.splitMaximalTorusBaseEquiv` identify the vertices with the support
of a base for the root datum of the split maximal torus of `D_L`. The support
is nonempty and cannot contain both opposite roots because it is linearly
independent. Its unique vertex has Cartan entry `2`, and the star action on a
singleton is trivial. These are the conditions in `HasInnerTypeA 1`.

The construction realizes the rank-one centralizer in Borel, *Linear Algebraic
Groups*, second enlarged edition (1991), Theorem 13.18 (4), by a cocharacter.
The use of its derived subgroup for a coroot component is the quadratic
counterpart of Platonov and Rapinchuk, *Algebraic Groups and Number Theory*
(1994), proof of Proposition 6.25, printed p. 394.

- `borel-1991-linear-algebraic-groups-second`, SHA-256
  `7c62e6b8fdb26c0490a3cce4afbd8c9d0c02fb90a1f03e21699bd21ecdfca16e`,
  Theorem 13.18 (4), printed p. 176 (PDF p. 187), and the proof of
  Proposition 14.2 (3), printed p. 181 (PDF p. 192).
- `platonov-rapinchuk-1994-algebraic-groups-number-theory`, SHA-256
  `c333b953ca0ace6306663f648cd853a75da55023bf873e0ef2688d997216717f`,
  proof of Proposition 6.25, printed p. 394 (PDF p. 404).
