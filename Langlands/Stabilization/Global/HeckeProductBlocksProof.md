# Leading blocks from product orbit equations: proof

`Langlands.Stabilization.Global.heckeProductBlocks` proves
[`HeckeProductBlocksStatement`](HeckeProductBlocks.md), the form of Arthur,
*The Endoscopic Classification of Representations*, Proposition 3.5.1,
stated there. Fix the premises `ProductLemmas`, a family system \(A\) and a
positive expansion \(E\) with `E.Bounded`. The proof constructs an explicit
`OrbitBlock` through every active index of a regular localization. The
global vanishing then follows from `HeckePositiveStatement`.

## Product rows

The field `positive` of `ProductLemmas`, applied to the field `leading`
(`LeadingOrbitSumsStatement`), gives `HeckePositiveStatement` for \(A\) and
\(E\). Its first global clause gives, for every compatible family \(Y\),
finite support of \(l\mapsto\) `E.term l Y`. For a localization \(K\) with
`K.Regular`, the field `rows` (`HeckeProductRowsStatement`), applied to the
fields `place`, `family`, `single`, to `E.Bounded`, to this finite support
and to `K.Regular.inputs`, gives `K.ProductRows`. Only `ProductRows` and
the fields `finite` and `triangular` of `Regular` are used below.

## The rank and the entries at one place

Let \(R\) be the rows of a local expansion, \(a_o(d)\) the entry
`R.entry o d`, \(n_{ds}\) and \(\gamma_s\) the coefficient and positive
multiplicity of an occurrence \(s\in T_d\), and \(\ell(d)\) the leading
orbit `R.leading d`, the orbit of the head occurrence. The rank of an
orbit \(o\) (`rank`) is the pair (`R.norm o`, `R.dim o`) in
`ℝ ×ₗ ℕᵒᵈ`: lexicographic, with the dimension in reverse order. Thus
\(\mathrm{rank}(o)\le\mathrm{rank}(o')\) if and only if the norm of \(o\)
is at most that of \(o'\) and, when the norms are equal,
\(\dim o'\le\dim o\) (`Prod.Lex.toLex_le_toLex'`). Complex numbers are
compared with `ComplexOrder`.

- `exists_of_entry_ne_zero`: if \(a_o(d)\neq0\), some summand of the
  defining sum is nonzero, so there is \(s\in T_d\) with orbit \(o\) and
  \(n_{ds}\neq0\).
- `entry_summand_nonneg`, `entry_nonneg`: suppose `R.Triangular` and that
  \(o\) has the norm and dimension of \(\ell(d)\). A summand of
  \(a_o(d)\) is zero unless the occurrence lies on \(o\) and
  \(n_{ds}\neq0\). In that case triangularity at the equal invariants gives
  \(n_{ds}>0\), so the summand \(n_{ds}\gamma_s\) is positive. Hence every
  summand, and \(a_o(d)\), is nonnegative.
- `entry_leading_pos` from [HeckeProductRowsProof](HeckeProductRowsProof.md): under `R.Triangular`, \(a_{\ell(d)}(d)>0\). The
  summands are nonnegative by the previous item. The head occurrence lies
  in \(T_d\) with \(n_{d,\mathrm{head}}\neq0\) (`R.diagonal`), its orbit is
  \(\ell(d)\), and triangularity makes \(n_{d,\mathrm{head}}\) positive, so
  its summand is positive (`Finset.sum_pos'`).
- `rank_le_of_entry_ne_zero`: under `R.Triangular`, if \(a_o(d)\neq0\) then
  \(\mathrm{rank}(o)\le\mathrm{rank}(\ell(d))\), and equality forces
  \(a_o(d)>0\). The first item gives an occurrence on \(o\) with nonzero
  coefficient. Triangularity for it is exactly the inequality of ranks.
  Equal ranks mean equal norms and dimensions, so \(a_o(d)\) is
  nonnegative and nonzero, hence positive.

## The block of an index

Let \(K\) be a regular localization with `K.ProductRows`, and let \(l\) be
active (`hasBlock_of_productRows`). Write \(o_x\) for the leading tuple
`K.leading (K.label x)` of an active index \(x\).

**Closed sets of orbits.** At each place \(v\) of \(S\), `FiniteBlocks`
applied to the leading orbit of the label of \(l\) at \(v\) gives a finite
set \(B_v\) containing it, such that a nonzero occurrence on an orbit of
\(B_v\) has the leading orbit of its index in \(B_v\). Let \(C\) be the
finite product of the \(B_v\) (`Fintype.piFinset`).

**The index set.** Let \(T\) consist of \(l\) and the active indices
\(x\) with `K.contribution o x` \(\neq0\) for some \(o\in C\). It is
finite, since \(C\) is finite and each contribution row has finite support
(`ProductRows.support`). For \(x\in T\) the tuple \(o_x\) lies in \(C\)
(`leading_mem`). For \(l\) this holds by the choice of the \(B_v\).
Otherwise `K.contribution o x` is \(c_x\prod_v a_{o_v}(\mathrm{label}(x)_v)\neq0\)
for some \(o\in C\), so every factor is nonzero. The first local item gives at
each place a nonzero occurrence on \(o_v\in B_v\), and closure puts the
leading orbit of \(\mathrm{label}(x)_v\) in \(B_v\). Consequently, if
\(x\in T\) and `K.contribution` \(o_x\) is nonzero at an index \(l'\),
then \(l'\) is active (`active_of_contribution_ne_zero`) and lies in \(T\).

**Probes.** For every active \(x\), `ProductRows.realize` at the tuple
\(o_x\) and the finite set \(T\) gives a family \(Y_x\) assembled from local
tests. On it `E.term l' Y_x` is `K.contribution` \(o_x\) at \(l'\) for every
index \(l'\), and `E.character y Y_x` is `K.entry` \(o_x\) at the label of
\(y\) for every \(y\in T\).

**Encoding the terms.** The finite set \(T\times T\) is enumerated by the
natural numbers below some \(N\) (`exists_code`, through
`Finset.equivFin`). This gives a map from \(\mathbb N\) to pairs of active
indices that is injective below \(N\) and maps onto \(T\times T\).

**The block.** The `OrbitBlock` has the following fields.

- `indices`: the image of \(T\) in the index type of \(E\). `S` is the set
  of places of \(K\), and `Rank` is `ℝ ×ₗ ℕᵒᵈ`.
- `weight i v`: the rank of the leading orbit of the label of \(i\) at
  \(v\). A retraction onto the active indices, the identity on active
  ones, makes this and the probe defined for every index. Its values at
  inactive indices play no role.
- `probe i`: the single test \(Y_i\) with coefficient \(1\).
- `terms i`: the codes \(b<N\) of pairs \((x,y)\) with \(x=i\). For such
  a code, `source b` is \(y\), the factor `n b v` is
  \(a_{(o_x)_v}(\mathrm{label}(y)_v)\), and `mult b` is \(1\).

The conditions are checked as follows. Let \(x\in T\).

- `outside`: for \(l'\) outside the block, the probe of \(x\) evaluated on
  \(c_{l'}\chi_{l'}\) is `E.term l' Y_x`, the contribution of \(o_x\) at
  \(l'\), which vanishes by the closure of \(T\).
- `entries`: for \(y\in T\), the probe of \(x\) evaluated on \(\chi_y\) is
  `K.entry` \(o_x\) at the label of \(y\), the product over \(v\) of
  \(a_{(o_x)_v}(\mathrm{label}(y)_v)\). In the sum over `terms x` only the
  code of \((x,y)\) has source \(y\), by injectivity of the enumeration,
  and it contributes this product times \(1\).
- `positive`: every source of a code below \(N\) lies in \(T\), and
  \(1>0\).
- `diagonal`: the code of \((x,x)\) lies in `terms x` with source \(x\),
  and its factor at \(v\) is the positive diagonal entry
  \(a_{\ell(d)}(d)\), \(d=\mathrm{label}(x)_v\) (`entry_leading_pos`).
- `triangular`: for the code of \((x,y)\), a nonzero factor at \(v\) is a
  nonzero entry \(a_{(o_x)_v}(\mathrm{label}(y)_v)\).
  `rank_le_of_entry_ne_zero` gives `weight x v ≤ weight y v`, with a
  positive factor at equality.

Finally \(l\in T\), the places of the block are those of \(K\), and every
index of the block is active. Its probe has size one and coefficient one,
and its test \(Y_x\) is assembled. This is `K.HasBlock l`.

## The global conclusions

The first conclusion is the construction above, for every regular
localization and active index. Under `Localizes`, every index \(l\) is
active in some regular localization, whose block contains \(l\). This is
`E.Isolates`. The last clause of `HeckePositiveStatement` then turns the
vanishing of \(\sum_e\) `E.piece e Y` on all compatible families into the
vanishing of every coefficient.

## Declarations

Public: `Langlands.Stabilization.Global.heckeProductBlocks`.

Private: `LocalFamily.Expansion.Rows.rank`,
`LocalFamily.Expansion.Rows.exists_of_entry_ne_zero`,
`LocalFamily.Expansion.Rows.entry_summand_nonneg`,
`LocalFamily.Expansion.Rows.entry_nonneg`,
`LocalFamily.Expansion.Rows.rank_le_of_entry_ne_zero`, `exists_code`,
`FamilySystem.PositiveExpansion.Localization.active_of_contribution_ne_zero`,
`FamilySystem.PositiveExpansion.Localization.contribution_of_active`,
`FamilySystem.PositiveExpansion.Localization.leading_mem`,
`FamilySystem.PositiveExpansion.Localization.hasBlock_of_productRows`.

## Dependencies

- `Langlands.Stabilization.Global.HeckeProductBlocks` (the statement,
  `ProductLemmas`, `Localization.Regular`, `Localization.HasBlock`,
  `Localizes`). Through its imports it supplies
  `Langlands.Stabilization.Global.HeckeProductRows` (`Localization`,
  `ProductRows`, `Realizes`, `contribution`, `entry`, `leading`),
  `Langlands.Stabilization.Global.HeckeLocal` (`Rows`, `entry`,
  `FiniteBlocks`, `Triangular`) and
  `Langlands.Stabilization.Global.HeckePositive` (`OrbitBlock`, `Probe`,
  `Isolates`, `HeckePositiveStatement`).
- Mathlib: `Fintype.piFinset`, `Finset.equivFin`, `Set.Finite.biUnion`,
  `Set.Finite.preimage`, `Finset.prod_ne_zero_iff`,
  `Finset.exists_ne_zero_of_sum_ne_zero`, `Finset.sum_nonneg`,
  `Finset.sum_pos'`, `Finset.sum_eq_single_of_mem`,
  `Prod.Lex.toLex_le_toLex'`, `Complex.zero_le_real`,
  `Complex.zero_lt_real`.
