# Characters of induced representations on Cartan subgroups

`Langlands.RealReductive.InducedCartanCharacterStatement` is S14.6 of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md).
It is stated for a linear real reductive group `R : RealReductiveGroup 𝔸 G` with
`R.IsConnectedRealPoints`, the scope of the real points of a connected algebraic group, which
permits several real connected components. `⁰G = R.zeroGroup` is the subgroup on which the
regular characters live.

## The two auxiliary definitions

For a parabolic pair `P = MAN` of `R`, `MA = P.leviSubgroup` is the centralizer of `A`, a real
reductive group `P.leviGroup`, and `M = P.zeroLeviSubgroup` carries the real reductive group
`P.zeroLevi` with `⁰M = P.zeroLevi.zeroGroup`.

* `ParabolicPair.inducingCharacterTerm P Θδ ν z`, for `z ∈ MA`, is
  `|D_{MA}(z)|^{1/2} Θδ(m) e^{ν(H)}`, where `z = m exp H` with `H = P.splitCoord z ∈ 𝔞` and
  `m = z (exp H)⁻¹ ∈ M` (`ParabolicPair.mul_splitPartExp_inv_mem`), and `D_{MA}` is
  `P.leviGroup.weylDiscriminant`. It is the term `|D_{MA}|^{1/2} (Θ_δ ⊗ e^ν)` of Knapp's
  formula. The function `Θδ` is defined on `⁰M`, and the definition reads `Θδ(m)` as `0` when
  `m ∉ ⁰M`. This case does not occur, since `⁰M = M`, but the definition does not use that
  fact.
* `ParabolicPair.IsLeviClassRepresentatives P h s`, for `h ∈ ⁰G` and a finite set `s ⊆ MA`,
  says that `s` is a set of representatives of the `MA`-conjugacy classes of the elements of
  `MA` that are `⁰G`-conjugate to `h`: every element of `s` has the form `g h g⁻¹` with
  `g ∈ ⁰G`, and every such `g h g⁻¹` that lies in `MA` is `MA`-conjugate to exactly one element
  of `s`. Distinct elements of `s` are therefore not `MA`-conjugate.

## The statement

Let `P` be a parabolic pair and `(δ, ν)` basic data, `P.IsBasicData δ ν`: `P` is cuspidal, `δ`
is an irreducible discrete series of `M` or a nondegenerate limit of discrete series of `M` that
is unitary on `M`, and `ν ∈ 𝔞_ℂ^*`
(`P.ComplexDual`). Let `Θδ` be a regular character function of `δ` on `⁰M`
(`IsRegularCharacterFunction` for `P.zeroLevi`, a character `χM` of the split component of
`M`, and a Haar measure `μM` of `⁰M`). Let `χ` be a character of the split component `A_G`
such that every `a ∈ A_G` acts on `π_{δ,ν}` by the scalar `χ(a)⁻¹`, and let `Θ` be a regular
character function of `π_{δ,ν}` for `χ` and a Haar measure `μ` of `⁰G`. Here `π_{δ,ν}` is the
normalized induced representation `P.normalizedInduction δ ν = Ind_{MAN}^G(δ ⊗ e^ν ⊗ 1)` of
the module `InducedRepresentation` (Knapp 1986, Ch. VII, §1, (7.2), printed p. 168); for data
satisfying `IsBasicData` the design note (item D7.2) calls it the basic representation. Then:

* (a) for `μ`-almost every `g ∈ ⁰G` with `R.IsRegular g` such that no conjugate `x g x⁻¹`
  (`x ∈ G`) lies in `MA`, `Θ(g) = 0`;
* (b) for every θ-stable Cartan subalgebra `𝔥` (`R.IsThetaStableCartan 𝔥`) whose Cartan
  subgroup `H' = R.cartanSubgroup 𝔥` lies in `MA`, and every Haar measure of `H'`, almost
  every `h ∈ H'` with `R.IsRegular h` satisfies: some finite `s` satisfies
  `P.IsLeviClassRepresentatives h s`, and for every such `s`,

  `|D_G(h)|^{1/2} Θ(h) = Σ_{x ∈ s} |D_{MA}(x)|^{1/2} (Θ_δ ⊗ e^ν)(x)`,

  with `D_G = R.weylDiscriminant` and the terms given by `inducingCharacterTerm`.

The condition on `χ` is the representation-side form of the design note's "`ν` has
`A_G`-part `χ⁻¹`": it is stated through the action of `A_G` on `π_{δ,ν}`, as in the
statements on tempered characters of the Library (for instance
`TemperedOrbitalSeparationStatement`), and it uses no comparison of `A_G` with `A`.

Part (b) asserts that a finite set of representatives exists, and since its formula holds for
every such set `s`, the sum does not depend on the choice of `s`. Both are part of the
statement: for a regular `h`, the elements of `MA` that are `⁰G`-conjugate to `h` are regular
in `MA` and fall into finitely many `MA`-conjugacy classes, and on the regular set of `MA` the
functions `D_{MA}` and `Θ_δ ⊗ e^ν` are invariant under conjugation by `MA`.

## The source and the form of the sum

Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples* (1986), §X.3,
printed pp. 347–353, works with a connected linear semisimple group (p. 347). There `⁰G = G`
and `A_G` is trivial. The character of an induced representation is computed from
`G = KMAN` and Fubini, with the result (10.20)–(10.23), printed pp. 347–349. The Weyl
integration formula on `G` and on `MA` gives (10.26), printed p. 350, and Lemma 10.17,
printed p. 351, compares `|D_{MA}|^{1/2}` times the orbital integral on `MA` of the parabolic
descent `f^{(P)}` with `|D_G|^{1/2}` times the orbital integral of `f` on `G`. The resulting
formula (10.27), printed p. 352, has the sum over the `w⁻¹ h w`, `w` running over
representatives of `W(G, H') / W(MA, H')`. On printed p. 353 Knapp observes that two
nonconjugate Cartan subgroups of `MA` can be conjugate in `G`, and that the expressions of
(10.27) for all Cartan subgroups of `MA` in one `G`-conjugacy class must then be added: for
`G = SL(4, ℝ)` and the upper block-triangular parabolic subgroup with two `2 × 2` blocks, `MA`
has four conjugacy classes of Cartan subgroups and `G` three. Here the two classes of `MA` with
one diagonal block and one block `ℂ^×` are exchanged by the permutation of the blocks, and on
such an `H'` the sum over `W(G, H') / W(MA, H')` alone misses the terms of the other class.

Part (b) therefore sums over representatives of all `MA`-classes in the `⁰G`-class of `h`.
When every Cartan subgroup of `MA` that is `⁰G`-conjugate to `H'` is `MA`-conjugate to `H'`,
the elements `w⁻¹ h w` above form such a set, and (b) is Knapp's (10.27). This holds when `𝔞`
is the split part of `𝔥`. Part (a) is the support statement of Knapp's Proposition 10.19,
printed p. 353, in the regular form.

## References

- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: Ch. VII, §1, (7.2), printed p. 168 (the induced
  representation); §X.3, (10.20)–(10.27), printed pp. 347–353, with
  Lemma 10.17, printed p. 351, and Proposition 10.19 and the remark on `SL(4, ℝ)`, printed
  p. 353.
