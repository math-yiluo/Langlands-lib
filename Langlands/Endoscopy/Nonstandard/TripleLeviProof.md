# Standard Levi subgroups under nonstandard correspondence: proof

`Langlands.Endoscopy.Nonstandard.tripleLevi` proves
[`TripleLeviStatement`](TripleLevi.md), the root and Lie class content of the
assertion of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I,
III.6.4, pp. 383–384, that $j_*$ induces a bijection of standard Levi subgroups to which
the stable correspondence applies. The conventions for $j_*$ are those of
[Triple](Triple.md), after Waldspurger, *L’endoscopie tordue n’est pas si tordue*, §1.7.
The helper lemmas are in the namespace `Langlands.Endoscopy.Nonstandard.TripleLeviProof`.

Throughout, $T$ is a `LeviTriple A B` over a field $F$ of characteristic zero with
algebraic closure $K$. It has the rational isogeny $j=$ `T.j` with `pull` $j^*$ on
rational characters and `push` $j_*$ on rational cocharacters, the root bijection
$\tau=$ `T.τ` from $B$ to $A$ and the positive scales $b=$ `T.b`, so that
$j^*(\beta_i)=b_i\,\alpha_{\tau i}$ (`T.roots`). For a standard face $m:M\to A$ write
$m^*$ for `m.pull` on characters, $m_*$ for `m.push` on cocharacters, and
$m^*_{\mathbb Q},m_{*,\mathbb Q}$ for their rationalizations (`LinearEquiv.baseChange ℤ ℚ`).

## The root formula and the bijection of standard root subsets

Let $\mu\in X_*(A)$, $\nu\in X_*(B)$ and $c\in\mathbb Q$ satisfy
$1\otimes\nu=c\,j_*(1\otimes\mu)$. The transpose identity of the isogeny and
`T.roots` give (`root'_eq`)
$$
\langle\beta_i,\nu\rangle=c\,b_i\,\langle\alpha_{\tau i},\mu\rangle .
$$
For $c>0$ this preserves vanishing (`root'_eq_zero_iff`) and nonnegativity
(`root'_nonneg_iff`), and `T.simple` matches the simple roots, so dominance transfers in
both directions. For fixedness under the star action, both groups have rational
chambers (`T.chamber₁`, `T.chamber₂`), so the star actions are the Galois actions in
`T.galois`, whose coweight clause gives
$s_B(\sigma)^{-1}(1\otimes\nu)=c\,j_*(s_A(\sigma)^{-1}(1\otimes\mu))$. Injectivity of
$j_*$, of multiplication by $c\neq 0$ and of rationalization on the free lattices
(`ratMap_cochar_injective`, from flatness) shows that $\mu$ is fixed exactly when $\nu$
is (`coweight_fixed_iff`). Together these give `dominantFixed_iff`.

In `standardRoots_iff`, starting from $\mu$, `DiagramCartanProof.exists_den` gives
$d\in\mathbb N_{>0}$ and $\nu$ with $1\otimes\nu=d\,j_*(1\otimes\mu)$; starting from
$\nu$, it gives $\mu$ with $1\otimes\mu=d\,j_*^{-1}(1\otimes\nu)$, that is
$c=d^{-1}$. In both cases `dominantFixed_iff` and `root'_eq_zero_iff` identify the
vanishing sets, $\{i\mid\langle\beta_i,\nu\rangle=0\}=\tau^{-1}\{k\mid
\langle\alpha_k,\mu\rangle=0\}$. This is the first clause of the statement.

For the second clause, `standardRoots_iff` supplies $\nu$ for a given $\mu$, and
`Weighted.diagramStandardLevi` realizes both by standard faces over $F$ using the
rational chambers of $A$ and $B$. The images of their root embeddings are the vanishing
sets by `DiagramStandardFace.image`.

## Facts about one standard face

For a face $m:M\to A$ at $\mu$:

- `height_index`: the height of $m(i)$ for the base of $A$ equals the height of $i$ for
  the base of $M$. Write $\alpha_i^M=\sum_{k}g_k\,\alpha_k^M$ over the simple roots of
  $M$ (`RootPairing.Base.exists_root_eq_sum_int`) and extend $g$ by zero along the
  embedding of indices. Since $m^*$ is an isomorphism with $m^*\alpha_{m(k)}=\alpha_k^M$
  and simple roots go to simple roots (`m.simple`), $\alpha_{m(i)}$ has the extended
  coefficients, and `RootPairing.Base.height_eq_sum` computes both heights as the same
  sum. Hence `isPos_index`: positivity is the same in $M$ and in $A$.
- `face_pairing`: $\langle m^*_{\mathbb Q}x,y\rangle_M=\langle x,m_{*,\mathbb Q}y
  \rangle_A$, from `m.pairing` after clearing denominators of both arguments
  (`PairedCut.clear_multiple`).
- `face_star`: $m^*_{\mathbb Q}$ intertwines the rational star actions on characters,
  the rationalization of `m.star`.
- `face_coweight_int` and `face_coweight`: $m_*$ intertwines the inverse coweight maps
  of the star actions, integrally and rationally. Integrally this is checked against
  every character of $A$, using `m.pairing`, the adjunction
  `DiagramForwardEllipticLeviProof.pair_weight_symm` and `m.star`, and the perfect
  pairing.
- `toral_push`: the toral point of $m_*\otimes K$ applied to $x\in K\otimes X_*(M)$ is
  the toral point of $x$ composed with $m^*$; on pure tensors this is `m.pairing`.
- `face_mapsTo`: the differential $dm$ maps the rational locus of the toral class of
  $X$ in $M$ into the rational locus of the class of $X\circ m^*$ in $A$. Write $X$ as
  the toral point of some $x$ (`DiagramLieCoverLattice.toral_bijective`). A geometric
  conjugator $u$ of a member $Y$ (`DiagramLieCoverTorus.mem_iff_vec`) maps to the
  conjugator $u\cdot m$ of $dm(Y)$, by naturality of scalar extension
  (`lieKernelMapLinear_targetMapLinear`), compatibility of the adjoint action with
  $m$ (`DiagramLieCoverClass.adjoint_target`) and `DiagramLeviCoverProof.vec_torus`
  for `m.torus`; `toral_push` identifies the resulting toral point with $X\circ m^*$.

## The restricted triple

Fix faces $m:M\to A$ at $\mu$ and $n:N\to B$ at $\nu$ with
$\operatorname{im}n=\tau^{-1}(\operatorname{im}m)$. The bijection `restrictIndex`
$\tau_M:I_N\to I_M$ is the composite of the index embedding of $n$ onto its image, of
$\tau$ restricted to the images, and of the inverse of the index embedding of $m$, so
that $m(\tau_M i)=\tau(n(i))$ (`index_restrictIndex`). The rational maps are
$$
j_M^*=m^*_{\mathbb Q}\circ j^*\circ(n^*_{\mathbb Q})^{-1},\qquad
j_{M,*}=(n_{*,\mathbb Q})^{-1}\circ j_*\circ m_{*,\mathbb Q}
$$
(`restrictPull`, `restrictPush`) and the scales are $b_M(i)=b(n(i))$. Then:

- `restrictPull_root`: $j_M^*\beta^N_i=b(n(i))\,\alpha^M_{\tau_M i}$, from `n.roots`,
  `T.roots` and `m.roots`; and `restrictPush_coroot`:
  $j_{M,*}\alpha^{M\vee}_{\tau_M i}=b(n(i))\,\beta^{N\vee}_i$, from `m.coroots`,
  `T.coroots` and `n.coroots`.
- `restrict_transpose`: the transpose identity, from `face_pairing` for both faces and
  the transpose identity of $j$.
- `carriesLines_of_scale`: if a linear isomorphism multiplies the vectors indexed by
  $\iota$ by nonzero scalars along a bijection $\iota\simeq\kappa$ that matches two
  subsets, it carries the set of lines of one subset onto that of the other. Applied to
  roots, simple roots (`restrict_simple`, from `n.simple`, `T.simple`, `m.simple`),
  coroots and simple coroots this completes `restrictIsogeny`.
- `restrict_galois`: the faces have rational chambers, so their Galois actions are the
  star actions; these are based (`simple_image`), and `face_star`, `face_coweight` for
  both faces together with `T.galois` give both clauses of `Isogeny.ActsTogether`.
- `restrict_positive`: from `isPos_index` for both faces and `T.positive`.

`restrict` assembles these into a `LeviTriple M N`. Quasi-splitness of $M$ and $N$ is
`Weighted.quasiSplit_of_rationalChamber` applied with `diagramStandardLevi` to the
rational chambers of the faces. `restrict_restricts` checks `LeviTriple.Restricts`:
$n_{*,\mathbb Q}\circ j_{M,*}=j_*\circ m_{*,\mathbb Q}$ by construction, together with
`index_restrictIndex` and the definition of the scales.

## Every restriction

Now let $L$ be any `LeviTriple M N` with `T.Restricts m n L`.

- `restricts_pull`: $j_L^*\circ n^*_{\mathbb Q}=m^*_{\mathbb Q}\circ j^*$. Both sides
  pair with every rational cocharacter of $M$ in the same way, by the transpose
  identities of $j_L$ and $j$, `face_pairing` and the first clause of `Restricts`; the
  rational pairing of $M$ is injective (`DiagramIsogeny.pairing_injective`).
- `lieMap_comp`: $(L.\mathrm{lieMap}\,X)\circ n^*=T.\mathrm{lieMap}(X\circ m^*)$.
  `clearedCharacterMaps` gives $f:X^*(B)\to X^*(A)$ with
  $1\otimes f(\chi)=e\,j^*(1\otimes\chi)$, $e$ the product of the two character indices
  of $j$. `toralTransport_eval` evaluates $T.\mathrm{lieMap}(X\circ m^*)$ at $e\chi$ as
  $X(m^*f\chi)$, and, through `restricts_pull`, evaluates $L.\mathrm{lieMap}\,X$ at
  $n^*(e\chi)$ as the same value. The integer $e$ is nonzero
  (`DiagramCartanProof.firstIndex_ne_zero`, `secondIndex_ne_zero`) and $K$ has
  characteristic zero, so $e$ cancels.
- Classes. Let $X\circ m^*$ be regular for $A$, $Y$ in the rational locus of $X$, and
  $L.\mathrm{Corresponds}\,Y\,Z$ through a toral point $X'$, so that $Y$ lies in the
  locus of $X'$ and $Z$ in that of $L.\mathrm{lieMap}\,X'$. The witness for
  $T.\mathrm{Corresponds}(dm\,Y)(dn\,Z)$ is $X'\circ m^*$. By `face_mapsTo`, $dm\,Y$
  lies in the loci of $X\circ m^*$ and $X'\circ m^*$, so these lie in one Weyl orbit of
  $A$ (`StableToralClassProof.orbit_eq_of_mem`) and $X'\circ m^*$ is regular
  (`DiagramInnerClassProof.toralRegular_of_orbit`). By `face_mapsTo` for $n$, $dn\,Z$
  lies in the locus of $(L.\mathrm{lieMap}\,X')\circ n^*$, which is
  $T.\mathrm{lieMap}(X'\circ m^*)$ by `lieMap_comp`.

Regularity of $X'$ for $M$, which is part of $L.\mathrm{Corresponds}$, is not used; the
ambient regularity hypothesis on $X\circ m^*$ is what makes the witness regular for $A$.
