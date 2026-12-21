# Restriction to an index-two subgroup: one piece or two conjugate pieces

Let `X` be a group, `H` a subgroup and `D : IndexTwo H` the index-two data of
[Extension](Extension.md): an element `ε ∉ H` with `ε * ε = 1` and
\(X = H \sqcup H\varepsilon\), the conjugation \(\theta(g) = \varepsilon g\varepsilon\) of `H`
(`D.conjugation`) and the quotient character `D.character` of `X` with kernel `H`.

This file collects the representation theory of the pair \((X, H)\) used in the index-two
case of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504), Appendix B, §§B.4–B.5, where `X` is the
group of rational points of \(G\rtimes\langle\theta\rangle\) and `H` that of `G`. For an
irreducible representation \(\tilde\pi\) of `X`, Clifford theory says that either the
restriction to `H` is irreducible, or it is the sum of an irreducible representation `ρ` of
`H` and its conjugate \(\rho\circ\theta\). The results below are stated for arbitrary
representations over `ℂ` and contain no topology except for the admissibility hypotheses of
Schur's lemma.

## Index-two facts

- `index_eq_two`, `normal`, `finiteIndex`: `H` has index two, hence is normal and of finite
  index.
- `mem_of_character`: `x ∈ H` when `D.character x = 1`.
- `character_eq_or`: a character \(\chi : X \to \mathbb C^\times\) trivial on `H` is trivial or
  equal to `D.character`. Indeed \(\chi(\varepsilon)^2 = 1\) and \(\chi(x)\chi(\varepsilon)=1\)
  for \(x\notin H\).

## Representations through `H` and `ε`

Let `σ` be a representation of `X` on `V`.

- `map_of_epsilon`: a linear map that intertwines the actions of all of `H` and of `ε` (from
  `σ` to another representation `σ'` of `X`) intertwines the actions of `X`, since every
  \(x\notin H\) is \((x\varepsilon)\varepsilon\) with \(x\varepsilon\in H\).
- `subrepresentation`: a submodule stable under `H` and under `σ ε` is a subrepresentation of
  `σ`.
- `isIrreducible_of_comp`: if the restriction `σ.comp H.subtype` is irreducible, so is `σ`; a
  subrepresentation of `σ` is one of the restriction.
- `not_equiv_twist`: if the restriction to `H` is irreducible and admissible, `σ` is not
  isomorphic to its twist `Langlands.twist D.character σ`. An isomorphism `e` would commute
  with `H`, hence be a scalar `z` by `admissibleSchur_scalarEndomorphism` applied to the
  restriction; but also \(e\,\sigma(\varepsilon) = -\sigma(\varepsilon)\,e\), so
  \(\sigma(\varepsilon)(e v) = 0\) and hence \(e v = 0\) for every `v`, which is impossible
  for an isomorphism of the nonzero space `V`.
- `equiv_or_equiv_twist`: if `σ` and `τ` are irreducible and their restrictions to `H` admit
  a nonzero intertwiner, then `σ ≅ τ` or `σ ≅ τ ⊗ D.character`. This is
  `Clifford.exists_twist_equiv_of_finiteIndex` (commutators of `X` lie in `H` because
  `D.character` is a character) combined with `character_eq_or` and `twist_one`.

## The column of a map from a representation of `H`

Let `ρ` be a representation of `H` on `W` and `j : ρ → σ|_H` an intertwiner. The column of
`j` is the linear map
\[
  \mathrm{column}(j) : W \times W \to V,\qquad (x, y) \mapsto j(x) + \sigma(\varepsilon)\,j(y).
\]
When it is bijective it identifies \(\sigma|_H\) with \(\rho \oplus (\rho\circ\theta)\):

- `column_apply` is the defining formula;
- `column_swap`: \(\sigma(\varepsilon)\) acts by \((x,y)\mapsto(y,x)\);
- `column_act`: \(g\in H\) acts by \((x, y) \mapsto (\rho(g)x, \rho(\theta g)y)\).

The main statements:

- `column_surjective`: if `σ` is irreducible and `j ≠ 0`, the column is surjective, since its
  range is stable under `H` and under `σ ε`.
- `column_bijective`: if moreover `ρ` is irreducible and `j` is not surjective, the column is
  bijective. The vectors `x` with \(j(x)\in\sigma(\varepsilon)\,j(W)\) form a
  subrepresentation of `ρ`. It is not all of `W`, for otherwise `j` would be surjective;
  so it is zero. A vector \((x,y)\) in the kernel has \(j(x) = \sigma(\varepsilon) j(-y)\),
  hence \(x = 0\); then \(j(y) = 0\), and `j` is injective by Schur
  (`Representation.IsIrreducible.injective_or_eq_zero`).
- `eq_zero_of_column`: if `σ` is irreducible and admissible and the column is bijective, every
  linear map \(e : W\to W\) with \(e\,\rho(g) = \rho(\theta g)\,e\) for all \(g\in H\) is
  zero. Transported along the column, \((x,y)\mapsto(e y, e x)\) commutes with `H` and with
  `σ ε`, so it is an endomorphism of `σ` by `map_of_epsilon`, hence a scalar `z`; applied to
  \((w,0)\) this gives \((0, e w) = (z w, 0)\), so \(e w = 0\).
- `isIrreducible_of_column`: conversely, if `ρ` is irreducible, the column is bijective and
  no nonzero `e` as above exists, then `σ` is irreducible. For a subrepresentation `Y`, the
  `x` with \(\mathrm{column}(x,0)\in Y\) form a subrepresentation of `ρ`. If it is `W`, then
  `Y` contains both copies (using `column_swap`) and is everything. If it is zero, the first
  coordinates of `Y` form a subrepresentation of `ρ`: if zero, `Y = 0`; if `W`, then `Y` is
  the graph of a linear map `e` with \(e\,\rho(g)=\rho(\theta g)\,e\). Then `e = 0`, so
  \(\mathrm{column}(w,0)\in Y\) for a nonzero `w`, contradicting the previous case.
- `twistEquiv`: with a bijective column, `σ` is isomorphic to `Langlands.twist D.character σ`:
  the map \((x, y)\mapsto (x, -y)\), transported along the column, commutes with `H` and
  anticommutes with `σ ε`, and `map_of_epsilon` applies to the twist.

So when the restriction of an irreducible admissible `σ` is \(\rho\oplus\rho\circ\theta\), the
representation is fixed by the twist and `ρ` is not isomorphic to its conjugate; when the
restriction is irreducible, the twist is a different representation.
