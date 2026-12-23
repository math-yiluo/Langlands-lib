# Transitivity of lattice extension along towers of base changes

Let \(B\) be a scheme, \(T\) a commutative group scheme over \(B\), and let
\(S_3 \xrightarrow{j_2} S_2 \xrightarrow{j_1} S_1 \xrightarrow{b_1} B\) be morphisms of schemes, with
structure maps \(b_2 = j_1 b_1\), \(b_3 = j_2 b_2\) and \(j_3 = j_2 j_1\) (the Lean statements take
\(b_2, b_3, j_3\) as separate morphisms with the equations `hc₁ : j₁ ≫ b₁ = b₂`,
`hc₂ : j₂ ≫ b₂ = b₃`, `hc₃ : j₃ ≫ b₁ = b₃` and `hj : j₂ ≫ j₁ = j₃`).

For a step \(S_K \xrightarrow{j} S_L \xrightarrow{b_L} B\) with composite \(b_K\), the Library's
`StarActionFiniteStage.towerCharacterOf b_L j T b_K hc` sends a character \(\chi\) of \(T_{S_L}\) to
the character of \(T_{S_K}\) obtained by base changing \(\chi\) along \(j\) and precomposing with the
canonical isomorphism `towerIsoOf b_L j T b_K hc : T_{S_K} ≅ (T_{S_L})_{S_K}`. A cocharacter
\(\nu\) of \(T_{S_L}\) is extended to `cocharacterLattice.congr (towerIsoOf b_L j T b_K hc).symm
(cocharacterLattice.baseChange j _ ν)`: base change along \(j\), then compose with the inverse
canonical isomorphism. This is the shape of `cocharacterLattice.towerExtension`.

## Main results

- `StarActionFiniteStage.towerCharacterOf_towerCharacterOf`: extending a character of
  \(T_{S_1}\) to \(T_{S_2}\) and then to \(T_{S_3}\) gives its extension from \(T_{S_1}\) to
  \(T_{S_3}\) along \(j_3\).
- `StarActionFiniteStage.cocharacter_tower_tower`: the same for cocharacters.

No splitting hypothesis on \(T\) is used.

## Proof

Everything is compared on points. A character of \(T_{S_3}\) is determined by its values on points
(`characterLattice.ext_points`), a cocharacter by its values on the points of \(\mathbb{G}_m\)
(`cocharacterLattice.ext_points`), and a point of a base change \(G_{S'}\) is determined by its
projection to \(G\) (`baseChangePoint_ext`, from `baseChangePointsEquiv`).

Auxiliary lemmas:

- `towerIsoOf_inv_left_fst` and `towerIsoOf_hom_left_fst`: the canonical isomorphism between
  \(T_{S_K}\) and \((T_{S_L})_{S_K}\) commutes with the projections to \(T\); the first is
  `baseChangeCompIso_inv_fst`, the second follows from it and `Iso.hom_inv_id`.
- `towerPoint_left_fst`: a point \(y\) of \(T_{S_K}\) over \(U\), and the point of \(T_{S_L}\) over
  \(U\) (seen over \(S_L\) by `Over.map j`) that it defines through the canonical isomorphism,
  have the same projection to \(T\).
- `towerCharacterOf_points`: the tower character at \(y\) is \(\chi\) at that point of
  \(T_{S_L}\) (from `characterLattice_baseChange_points`).
- `gm_baseChangePoint_points`: base change along \(j\) of a point of \(\mathbb{G}_m\) gives the same
  unit (`Gm.baseChangeUnitsEquiv_baseChangeIso_inv`).
- `cocharacter_baseChange_points_left`: the base change of a cocharacter \(\nu\) at a point \(x\) of
  \(\mathbb{G}_m\) projects to the value of \(\nu\) at the base-changed point \(x\)
  (from `Dynamic.baseChangePointsEquiv_baseChangeCocharacter` and
  `cocharacterLattice.groupHom_baseChange_dynamic`).
- `towerCocharacter_points_left`: combining the last lemma with `towerIsoOf_inv_left_fst`, the
  extended cocharacter at \(x\) projects to \(T\) as \(\nu\) does at the base-changed point.

For characters, `towerCharacterOf_points` applied three times turns both sides at a point \(y\) of
\(T_{S_3}\) over \(U\) into \(\chi\) at a point of \(T_{S_1}\): once over \(U\) seen over \(S_1\)
through \(j_2\) and then \(j_1\), once through \(j_2 j_1\). These two objects over \(S_1\) are related
by the identity of \(U\), and `towerPoint_left_fst` shows that the two points correspond under it
(same projection to \(T\)). Naturality of the units of \(\mathbb{G}_m\) (`Gm.pointsEquiv_naturality`)
along the identity of \(U\) gives equal units.

For cocharacters, after `baseChangePoint_ext` it suffices to compare projections to \(T\) of the two
sides at a point \(x\) of \(\mathbb{G}_m\) over \(U\). `towerCocharacter_points_left` applied twice
to the left side and once to the right side turns both into the projection of \(\nu\) at a
base-changed point of \(\mathbb{G}_m\) over \(S_1\). The two base-changed points again differ by the
identity of \(U\): their units agree by `gm_baseChangePoint_points` and `Gm.pointsEquiv_naturality`,
and `Gm.pointsEquiv` is injective.
