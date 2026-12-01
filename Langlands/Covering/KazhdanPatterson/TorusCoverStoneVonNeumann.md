# Genuine representations of the torus cover

This module formalizes the representation theory of the cover of the
diagonal torus in §0.3 of Kazhdan and Patterson (see Sources): the
induced representations \(\pi_{\omega,\omega',H}\), their
irreducibility, and the independence of their isomorphism class of the
choices made. Kazhdan and Patterson give the general argument for a
"Heisenberg group"; here it is obtained from the Stone–von Neumann
theorem for groups of Heisenberg type of the module
`Langlands.Covering.KazhdanPatterson.HeisenbergStoneVonNeumann`. All
groups carry no topology and all representations are complex
representations on arbitrary vector spaces.

Let \(U\) and \(A\) be commutative groups, \(H\colon U\times U\to A\) a
bimultiplicative pairing (`H : U →* U →* A`), \(c\) an integer and
\(r\) a natural number. `TorusCover H c` is the central extension
\(1\to A\xrightarrow{i}\widetilde T\xrightarrow{p}U^r\to1\) of the
diagonal group \(U^r\) (`Fin r → U`) by the cocycle
\[
(t,s)\longmapsto\prod_{j<k}H(t_j,s_k)\,
H\Bigl(\prod_j t_j,\prod_k s_k\Bigr)^{c}
\]
(`torusCocycle H c`, module `Langlands.Covering.KazhdanPatterson.TorusCover`,
the cocycle of the bimultiplicative pairing `torusPairing H c` of the module
`Langlands.Covering.KazhdanPatterson.Torus`),
with coefficient inclusion \(i\) (`inl`) and projection \(p\)
(`projection`). The commutator pairing \(\{t,s\}\)
(`torusCommutatorPairing H c`) satisfies
\([x,y]=i(\{p(x),p(y)\})\). Its kernel \(U^r_0\) (`torusRadical H c`,
module `Langlands.Covering.KazhdanPatterson.TorusRadical`) has inverse
image the centre \(Z(\widetilde T)\) (`torusCover_center_eq`). A
subgroup \(T\le U^r\) is isotropic (`IsTorusIsotropic H c T`) if
\(\{t,s\}=1\) for \(t,s\in T\), and maximal isotropic if
`Maximal (IsTorusIsotropic H c) T`. Write
\(\widetilde T_T=p^{-1}(T)\) (`T.comap (projection (torusCocycle H c))`).

The hypotheses, in the names of the Lean binders:

- `[Finite A] [IsCyclic A]`: the coefficient group is finite and cyclic;
- `hfin : Finite ((Fin r → U) ⧸ torusRadical H c)`: the radical
  \(U^r_0\) has finite index in \(U^r\);
- `hT : Maximal (IsTorusIsotropic H c) T`: \(T\) is maximal isotropic;
- `ω' : T.comap (projection (torusCocycle H c)) →* ℂˣ`: a character of
  \(\widetilde T_T\);
- `hω'`: the map \(a\mapsto\omega'(i(a))\) on \(A\) is injective.

Each declaration below lists the hypotheses it uses.

## The torus cover is of Heisenberg type

- `torusCover_isHeisenbergType H c hfin` (`[Finite A] [IsCyclic A]`,
  `hfin`): the pair \((\widetilde T,i(A))\) is of Heisenberg type
  (`IsHeisenbergType (inl (torusCocycle H c)).range`, module
  `Langlands.Covering.KazhdanPatterson.HeisenbergLagrangian`). The image
  \(i(A)\) is central (`CentralTwoCocycle.inl_mem_center`), finite and
  cyclic as a quotient of \(A\), and contains every commutator by the
  commutator formula `torusCover_commutator`. Since \(Z(\widetilde T)\)
  is the kernel of the surjection \(\widetilde T\to U^r/U^r_0\),
  \(\widetilde T/Z(\widetilde T)\cong U^r/U^r_0\), which is finite by
  `hfin`.
- `isLagrangian_comap_of_maximal` (`hT`): \(\widetilde T_T\) is a
  Lagrangian subgroup (`IsLagrangian`: equal to its centralizer). By
  `torusCover_maximalAbelian_iff` it is maximal commutative, and the
  Library's `Langlands.GroupTheory.isMaximalCommutative_iff_centralizer_eq`
  (module `Langlands.GroupTheory.MaximalCommutativeSubgroup`) turns this
  into the centralizer condition.
- `center_le_comap_of_maximal` (`hT`): \(Z(\widetilde T)\le\widetilde T_T\),
  as for every Lagrangian subgroup (`IsLagrangian.center_le`).
- `inl_mem_comap T a` (no hypothesis): \(i(a)\in\widetilde T_T\) for
  every subgroup \(T\) and \(a\in A\), since \(p(i(a))=1\).
- `exists_maximal_isTorusIsotropic H c hfin`
  (`[Finite A] [IsCyclic A]`, `hfin`): a maximal isotropic subgroup
  exists. A group of Heisenberg type has a Lagrangian subgroup
  (`exists_isLagrangian`); it is maximal commutative, hence the inverse
  image of a maximal isotropic subgroup by
  `torusCover_maximalAbelian_iff`.
- `exists_extension_of_maximal` (`hT`; a character
  `ω : center (TorusCover H c) →* ℂˣ`): \(\omega\) extends to a
  character \(\omega'\) of \(\widetilde T_T\). The subgroup
  \(\widetilde T_T\) is commutative, and characters with values in
  \(\mathbb C^\times\) extend along injective homomorphisms of
  commutative groups (`Langlands.Topology.exists_complex_character_extension`,
  module `Langlands.Topology.ComplexCharacterExtension`).

## The representations \(\pi_{\omega,\omega',T}\)

- `torusCoverInducedRepresentation T ω'` (defined for every subgroup
  \(T\le U^r\) and every character \(\omega'\) of \(\widetilde T_T\)):
  the representation \(\operatorname{Ind}_{\widetilde T_T}^{\widetilde T}\omega'\),
  an abbreviation (`abbrev`) of `stoneVonNeumannRepresentation` of
  \(\widetilde T_T\) and \(\omega'\), which is itself the Library's
  `Langlands.FiniteRep.characterCoind`; the name records Kazhdan and
  Patterson's \(\pi_{\omega,\omega',H}\). The group \(\widetilde T\) acts by right translation on
  the functions \(f\colon\widetilde T\to\mathbb C\) with
  \(f(hg)=\omega'(h)f(g)\) for \(h\in\widetilde T_T\) (Mathlib's
  coinduction `Representation.coind`).
- `torusCoverInducedRepresentation_apply_of_mem_center` (`hT`): a
  central element \(z\) acts by the scalar \(\omega'(z)\)
  (`stoneVonNeumannRepresentation_apply_of_mem_center`).
- `injective_comp_inclusion_of_maximal` (all hypotheses of the list
  above): the restriction of \(\omega'\) to the subgroup \(i(A)\) is
  injective, the form of `hω'` used for groups of Heisenberg type.
- `isIrreducible_torusCoverInducedRepresentation` (all hypotheses):
  \(\pi_{\omega,\omega',T}\) is irreducible. This is
  `isIrreducible_stoneVonNeumannRepresentation` for
  \((\widetilde T,i(A))\) and the Lagrangian subgroup \(\widetilde T_T\).
- `nonempty_equiv_torusCoverInducedRepresentation` (all hypotheses; an
  irreducible representation \(\pi\), `hπi : π.IsIrreducible`, with
  `hπ`: \(\pi(z)v=\omega'(z)v\) for \(z\in Z(\widetilde T)\) and all
  \(v\)): \(\pi\cong\pi_{\omega,\omega',T}\). This is
  `nonempty_equiv_stoneVonNeumannRepresentation`.
- `nonempty_equiv_torusCoverInducedRepresentation_of_maximal` (all
  hypotheses; a second maximal isotropic subgroup \(T'\), `hT'`, and a
  character \(\omega''\) of \(\widetilde T_{T'}\) with
  `hω`: \(\omega''(z)=\omega'(z)\) for \(z\in Z(\widetilde T)\)):
  \(\pi_{\omega,\omega'',T'}\cong\pi_{\omega,\omega',T}\). This is
  `nonempty_equiv_stoneVonNeumannRepresentation_of_isLagrangian`.

## Sources

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142, §0.3 "Heisenberg groups". Literature ID
`kazhdan-patterson-1984-metaplectic-forms`, SHA-256
`0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
[DOI](https://doi.org/10.1007/BF02698770)

- Printed p. 52 (PDF p. 19): locally compact abelian groups \(G\),
  \(A\) and a bicharacter \(G\times G\to A\), with "A is cyclic in the
  sense that there exists a continuous faithful unitary representation
  \(\varepsilon\colon A\to\mathbb C^\times\) which we consider fixed. In
  our case A will generally be a finite group, G will be a torus in
  \(\mathrm{GL}_r\)".
- Printed p. 53 (PDF p. 20): the central extension \(\widetilde G\),
  the commutator \(\{g_1,g_2\}=(g_1,g_2)(g_2,g_1)^{-1}\), the radical
  \(G_0\), and "call a subgroup \(H\subset G\) isotropic if
  \(\{h,h'\}=1\) for \(h,h'\in H\), and maximal isotropic if it is
  maximal with respect to this property. Otherwise expressed, \(H\) is
  such that \(\widetilde H=p^{-1}(H)\) is a maximal abelian subgroup of
  \(\widetilde G\)."
- Printed p. 54 (PDF p. 21): "Now let \(\widetilde G_0=p^{-1}(G_0)\)
  … Let \(\omega\colon\widetilde G_0\to\mathbb C^\times\) be a
  quasicharacter, such that \(\omega\circ i=\varepsilon\) on \(A\).
  Then there exists a quasicharacter \(\omega'\colon\widetilde H\to
  \mathbb C^\times\) extending \(\omega\) (an easy exercise)." The
  representation \(\pi_{\omega,\omega',H}\) is induced from
  \(\omega'\).
- Printed p. 55 (PDF p. 22): "By an analogue of Mackey's criterion
  \((\pi_{\omega,\omega',H},V_{\omega,\omega',H})\) is irreducible. Its
  class does not depend on the choice of \(\omega'\)." "Now we show
  that in fact it does not depend on the choice of \(H\)." The same
  page takes, for a skew-symmetric bicharacter \((\,,\,)\) on an
  abelian group \(\Gamma\) with values in \(\mathbb C^\times\),
  \(G=\Gamma^r\) with the pairing
  \((g,g')=\prod_{i<j}(g_i,g'_j)\cdot(\prod_k g_k,\prod_l g'_l)^c\).
  This is the formula of `torusPairing H c` above, with \(\Gamma=U\)
  and \(H\) in place of \((\,,\,)\); here \(H\) takes values in
  \(A\) and is not assumed skew-symmetric.
- Printed p. 58 (PDF p. 25): for the cover of \(\mathrm{GL}_r\), "the
  class of \(\pi_{\widetilde H}(\omega')\) depends only on \(\omega\),
  as we saw in § 0.3."

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659),
§3.2, printed p. 1048 (PDF p. 8), define groups of Heisenberg type:
\(A\) finite, cyclic and central, \([N,N]\subset A\), and \(N/Z(N)\)
finite.

Correspondence and differences:

- Kazhdan and Patterson's \(G\) is the diagonal group \(U^r\), their
  \(G_0\) is `torusRadical H c`, their \(\widetilde G_0\) is
  \(Z(\widetilde T)\) (`torusCover_center_eq`), and their maximal
  isotropic \(H\) is the subgroup written \(T\) here (the letter \(H\)
  names the pairing). Their \(\omega\) is \(\omega'\) restricted to
  \(Z(\widetilde T)\); their condition \(\omega\circ i=\varepsilon\)
  with \(\varepsilon\) faithful is replaced by the injectivity of
  \(\omega'\circ i\) (`hω'`), with no fixed \(\varepsilon\).
- The source works with locally compact groups and quasicharacters;
  here there is no topology. The hypothesis `hfin`, finiteness of
  \(U^r/U^r_0\), is assumed and not derived: the Lean statements do not
  specialize to a local field. The induction is algebraic; the source
  remarks (printed p. 55) that for a \(p\)-adic group its induction
  coincides with the algebraic one.
- That the torus cover is of Heisenberg type in the sense of Kaplan,
  Lapid and Zou is not stated in either source; it is derived here from
  the commutator formula and the description of the centre, under the
  hypotheses listed.
- The source proves irreducibility by "an analogue of Mackey's
  criterion" and the independence of \(\omega'\) and \(H\) by explicit
  intertwining operators. The Lean proofs instead apply the
  Stone–von Neumann theorem for groups of Heisenberg type: Mackey's
  criterion for irreducibility, and the classification of the
  irreducible representations with a given central character, which
  gives both independence statements at once
  (`nonempty_equiv_torusCoverInducedRepresentation_of_maximal`). The
  classification `nonempty_equiv_torusCoverInducedRepresentation` is
  not stated in §0.3 and is derived here.
- The character extension statement `exists_extension_of_maximal` holds
  for every character of \(Z(\widetilde T)\), with no condition on
  \(A\), and for every maximal isotropic \(T\).
- The module `Langlands.Covering.KazhdanPatterson.TorusRestriction`
  identifies `TorusCover H c` with the inverse image of the diagonal
  torus in a cover of \(\mathrm{GL}_r(F)\) whose cocycle restricts to
  `torusPairing H c` there (`torusCoverEquiv`). This module does not
  transport the results through that identification.
