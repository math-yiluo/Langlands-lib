# Proof of the facts about the Jacquet integrals of Kazhdan and Patterson

The theorem `Langlands.KazhdanPatterson.kpWhittakerIntegral` proves
`KPWhittakerIntegralStatement.{u}` (module
`Langlands.Covering.KazhdanPatterson.KPWhittakerIntegralStatement`). This is §I.3 of Kazhdan and
Patterson, *Metaplectic forms*, printed pp. 74–75 (PDF pp. 41–42). Consider the parameter-`c`
covers of `GL_{r+1}(F)`, an inducing datum `P` in the convergence chamber of the longest element,
a lift `g` of the longest permutation matrix, a Haar measure `μ` on the lifted upper unipotent
group `Ũ` and a nontrivial unitary additive character `ψ`. For these the Jacquet integrals `ℓ η`
over the covered torus:

1. converge absolutely;
2. are Whittaker functionals;
3. satisfy `ℓ(h η) = (ω'δ^{1/2})(h) ℓ(η)` for `h ∈ P.subgroup`;
4. are separated by test vectors (Lemma I.3.1);
5. span the space of Whittaker functionals.

The proof uses two modules:

- `Langlands.Covering.KazhdanPatterson.KPWhittakerIntegralConvergence` for items 1–3;
- `Langlands.Covering.KazhdanPatterson.KPWhittakerTestVector` for item 4.

Item 5 combines item 4 with the dimension formula `kpWhittakerDimension` (Lemma I.3.2).

## Spanning from separation

`span_range_eq_of_separating` is a statement of linear algebra. Let `G` be a group, `Ω` a subgroup
of finite index, and `W` a space of linear forms on a complex vector space `V` of rank
`Ω.index`. Let `ℓ : G → V*` take values in `W`. Suppose that for each `η` some `f` has
`ℓ η' f ≠ 0 ↔ η'⁻¹ η ∈ Ω` for all `η'`. Then the `ℓ η` span `W`.

The proof takes the forms `ℓ(q.out)` at representatives of the left cosets `q ∈ G ⧸ Ω`. These are
linearly independent. Suppose a finite combination `∑ c_q ℓ(q.out)` vanishes, and evaluate it at
the vector `f` separating at `q.out`. By the separation property and `QuotientGroup.eq`, only the
term of `q` survives, and `ℓ(q.out) f ≠ 0`, so `c_q = 0`. Their span has dimension
`Nat.card (G ⧸ Ω) = Ω.index`, which equals the dimension of `W`. So it is `W`
(`Submodule.eq_of_le_of_finrank_eq`). It lies inside the span of all the `ℓ η`, which lies in `W`.

## The linear forms

`kpWhittakerIntegralForm hn P ψ η g μ hint` is `f ↦ ∫ kpWhittakerIntegrand hn P ψ η g f u dμ(u)`
as an element of `Module.Dual ℂ (P.principalSeries hn).obj`. It takes a hypothesis `hint` that the
integrand is integrable for every `f`. Additivity is `integral_add`; homogeneity is
`integral_const_mul`. Both use that scalar values and the integrand are linear in `f`.
`kpWhittakerIntegralForm_apply` records its value.

## Assembly at one cover

`kpWhittakerIntegralAtCover σ H c hn hA hσ` proves `KPWhittakerIntegralAtCover σ H c hn hA hσ`.
Fix `D`, `ε`, `P`, `π`, the norm condition `hroot`, `g`, `μ` and `ψ`.

- **Convergence.** `kpIntertwiningConvergenceAtCover` applies to the longest permutation
  `Fin.revPerm`, which inverts every pair `i < j`, so `hroot` is its root condition. For every
  Haar measure `μ'` on the lifted intertwining subgroup of `g`, it gives an intertwiner realized
  by an absolutely convergent integral (`HasKPIntertwiningIntegral`). The integrability part is
  the hypothesis `hconv` of `integrable_kpWhittakerIntegrand`, which gives integrability of the
  Jacquet integrand at every `η` and every `f`.
- **The family.** `ℓ η = kpWhittakerIntegralForm hn P ψ η.val g μ _`. Item 1 holds by
  definition.
- **Item 2.** This is `integral_kpWhittakerIntegrand_action`, the condition of
  `mem_kpWhittakerFunctionals`.
- **Item 3.** Rewrite the integrand with `kpWhittakerIntegrand_shift` and take out the constant
  (`integral_const_mul`).
- **Item 4.** This is `exists_kpWhittakerTestVector`.
- **Item 5.** `kpWhittakerDimension` applied to `P.subgroup`, `P.maximal`, `P.character`,
  `P.continuous_character` and `P.coefficient` gives that `P.subgroup` has finite index. It also
  gives that the Whittaker functionals on `P.principalSeries hn`, which is by definition
  `kpGenuinePrincipalSeries` of these data, have rank `P.subgroup.index`. Then
  `span_range_eq_of_separating` with items 2 and 4 gives the spanning.

## The statement

`kpWhittakerIntegral` introduces the binders of `KPWhittakerIntegralStatement`, among them the
cocycle `σ = steinbergKPCocycle hc ψ n hn hA H c` and its torus formula `hσ`. It applies
`kpWhittakerIntegralAtCover`. The proof uses neither the choice of `H` (Hilbert symbol or its
inverse) nor the primitive root of unity: the result at one cover needs only the torus formula
`hσ`.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
DOI 10.1007/BF02698770, §I.3, printed pp. 74–75 (PDF pp. 41–42). The spanning argument follows
the source: the `λ_η` over coset representatives of `H̃_*\H̃` are linearly independent by
Lemma I.3.1, and Lemma I.3.2 gives the dimension `Card(H̃_*\H̃)`. The Library indexes cosets as
left cosets `η Ω` (`G ⧸ Ω`). The source writes `H̃_*\H̃`. The two coset spaces coincide because
`H̃_*` is normal in `H̃` (`KPPrincipalSeriesCharacter.subgroup_normal`).
