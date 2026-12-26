# Weight-space decompositions attached to chambers and walls

This module is a lemma file. It is used by the proof of
`Langlands.Stabilization.Local.Archimedean.ArthurConstantIndependenceStatement`, which is in
`ArthurCoefficientIndependence.lean`. The module proves that for every chamber `S` the triple
`(D.P₁ S, D.A, D.V S)` of a `RealLeviDatum` satisfies the hypotheses of
`ArthurDecompositionStatement`:
$$\mathfrak p_1\oplus(\mathfrak a\oplus\mathfrak u_{\bar S})=\mathfrak g,\qquad
\mathfrak a\cap\mathfrak u_{\bar S}=0 .$$
It proves the same for the analogous triples attached to a point of a wall, which have a smaller
abelian part. These are the direct sums
$U(G)=\mathfrak p_1U(G)\oplus\mathrm{Sym}(\mathfrak a_{\widetilde M})U_{\bar P}\mathfrak u_{\bar P}
\oplus\mathrm{Sym}(\mathfrak a_{\widetilde M})$ that Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, IX.1.6, printed p. 992, start from. At the level of
$\mathfrak g$ they are standard facts about root-space decompositions. Here they are proved from
the axioms of `RealLeviDatum`.

## Weight coordinates

Throughout, `b : Basis (Fin r) ℂ L` is a basis of $\mathfrak g$ made of weight vectors,
`b i ∈ weightSpace L (χ i)`. The Library's `IsSplitCartan.exists_ordered_weight_basis` provides
one.

* `weightSup P` is the sum of the weight spaces of the weights `χ : H → ℂ` with `P χ`.
  `mem_weightSup_iff` says that `x ∈ weightSup P` exactly when every coordinate `b.repr x i ≠ 0`
  has `P (χ i)`. `weightSup_congr` says that `weightSup P = weightSup Q` when `P` and `Q` agree on
  the weights `χ i`. `weightSup_eq_iSup` identifies `weightSup P` with the indexed supremum used in
  the fields `P₁_eq` and `V_eq` of `RealLeviDatum`.
* `repr_lie_cartan` computes the coordinates of `⁅t, x⁆` for `t ∈ 𝔥`.
  `weight_eq_zero_of_repr_ne_zero` and `lie_eq_zero_of_mem_cartan` follow from it.
  `bilin_weightSpace_cartan_eq_zero` says that an invariant form pairs a weight space of a nonzero
  weight trivially with `𝔥`.
* `orthCentralizer B A'` is the space of `X` with `⁅z, X⁆ = 0` and `B X z = 0` for all `z ∈ A'`.
  This is `𝔪₁` when `A' = 𝔞`: `RealLeviDatum.m₁_eq_orthCentralizer`.
* The lemmas `eq_sum_bilin_of_mem_span`, `bilin_comm_of_mem_span`, `exists_bilin_eq_of_span` and
  `eq_zero_of_bilin_span` say the following. On the complex span of a real subspace on which `B`
  is the inner product, `B` is symmetric and nondegenerate. Moreover every element of `𝔥` has the
  same pairing with that span as some element of the span (orthogonal projection).

## The decomposition at a point

`isCompl_orthCentralizer` takes a subspace `A' ⊆ 𝔥`, a point `t₀ ∈ A'` and the following
hypotheses:

* every weight vector `b i` with `Re χ_i(t₀) = 0` commutes with `A'`;
* every `t ∈ 𝔥` has the same `B`-pairing with `A'` as some element of `A'`;
* `B` is nondegenerate on `A'`.

Under these hypotheses it proves
$$\bigl(\mathrm{orthCentralizer}\,B\,A' \oplus \mathfrak u\bigr)\ \oplus\
\bigl(A' \oplus \bar{\mathfrak u}\bigr) = \mathfrak g ,$$
where $\mathfrak u$ (resp. $\bar{\mathfrak u}$) is the sum of the weight spaces with
$\operatorname{Re}\chi(t_0)>0$ (resp. $<0$). Here is the proof. A basis vector `b i` with
`Re χ_i(t₀) ≠ 0` lies in $\mathfrak u$ or $\bar{\mathfrak u}$. A basis vector with
`Re χ_i(t₀) = 0` and `χ_i ≠ 0` lies in the orthogonal centralizer, by the first hypothesis and
`bilin_weightSpace_cartan_eq_zero`. A vector of `𝔥` splits as an element of `A'` plus an element
of the orthogonal centralizer, by the second hypothesis. This gives the sum. Disjointness follows
from the coordinates and the nondegeneracy of `B` on `A'`. `inf_weightSup_neg_eq_bot` proves
$A'\cap\bar{\mathfrak u}=0$ for every `A' ⊆ 𝔥`.

## Application to Levi data

In the namespace `RealLeviDatum`:

* `spanOf j` is the complex span of `ι (j F)` for a real linear map `j : F → 𝔞_M`. With `j` the
  identity this is `A` (`spanOf_id`). `spanOf_le_cartan` and `isLieAbelian_A` say that `A` lies
  in the abelian algebra `𝔥`.
* `exists_pos_iff` and `exists_neg_iff` concern a weight `χ` with nonzero weight space, a point
  `h ∈ 𝔞_M` and `S = posSet R h`, the set of roots positive at `h`. They translate the condition
  "some `ρ ∈ S` agrees with `χ` on `𝔞_M`" (resp. with `-χ`) into `0 < Re χ(ι h)`
  (resp. `< 0`).
* `P₁_eq_weightSup` and `V_eq_weightSup` rewrite `D.P₁ S` and `D.V S` as
  `orthCentralizer B A ⊔ weightSup (0 < Re ψ(ι h))` and `weightSup (Re ψ(ι h) < 0)`.
* `isCompl_spanOf` takes an isometric `j` and a point `h` of `F` at which every root of `R` that
  vanishes at `j h` vanishes on `j F`. It applies `isCompl_orthCentralizer` to `A' = spanOf j`
  and `t₀ = ι (j h)`.
* `isCompl_chamber` specializes this to `j = id` and a regular point of the chamber. It gives the
  hypotheses of `ArthurDecompositionStatement` for `(D.P₁ S, D.A, D.V S)`.
