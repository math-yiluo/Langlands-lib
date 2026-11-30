# Local inputs for the well-definedness of the local terms on curves

Module `Langlands.Correspondence.Laumon.LocalTermsInputs`, namespace `Langlands.Henniart.Laumon`.
It imports `Langlands.Correspondence.Laumon.EulerPoincare` and states four propositions about a
smooth curve over a finite field. Laumon uses them in (2.2.1) (Laumon 1987, pp. 155–156) to
define the local terms `r_z(K)`, `s_z(K)` and `a_z(K)` and to see that they are well defined.
The file states the four propositions and their conjunction `LocalTermsInputStatement`, and does
not prove them. The module `Langlands.Correspondence.Laumon.LocalTermsReduction` proves that
`LocalTermsInputStatement` implies `LocalTermsStatement`.

## Common hypotheses

Each statement quantifies over the hypotheses of `LocalTermsStatement`: a finite field `k`, a
prime `ℓ` different from the characteristic of `k`, and a `k`-scheme `X` (an object of
`Over (Spec k)`) that is smooth of relative dimension one, locally of finite type, separated,
quasi-compact and integral. Closed points are the points of `X.left.finitePoints`, those with
finite residue field. `PointCompletionChoice X.left z` is the structure of `EulerPoincare`: an
affine open `W ∋ z`, a maximal ideal `Q` above `z` of the integral closure of `Γ(X, W)` in the
separable closure of `K(X)` (a place of `K(X)^sep` above `z`), and a completion datum
`PlaceCompletionDatum` at `Q`.

## Statements

| Declaration | Statement |
|---|---|
| `LisseStalkDimensionStatement` | if `𝓗^i K` is lisse on an open `U`, then `stalkDimension k ℓ X K i z = dim 𝓗^i(K)_η̄` at every closed point `z ∈ U` |
| `PointCompletionChoiceExistenceStatement` | at every closed point `z` there is a `PointCompletionChoice X.left z` |
| `CompletionSwanIndependenceStatement` | for a lisse sheaf `F` on a nonempty open `U` and a closed point `z`, `completionSwan U ℓ F c.datum = completionSwan U ℓ F c'.datum` for all completion choices `c`, `c'` at `z` |
| `UnramifiedCompletionSwanStatement` | for a lisse sheaf `F` on a nonempty open `U` and a closed point `z ∈ U`, `completionSwan U ℓ F c.datum = 0` for every completion choice `c` at `z` |
| `LocalTermsInputStatement` | the conjunction of the four |

In `LisseStalkDimensionStatement`, `K` is a bounded constructible `ℓ`-adic complex on `X`. Its
left side is the dimension of the stalk at `z̄` of the `i`-th cohomology sheaf of the Weil
realization of `K` on `X_k̄`. Its right side is the dimension of the generic geometric stalk of the
`ℓ`-adic sheaf `𝓗^i K`.

## Sources

- Laumon 1987, (2.2.1), p. 155. For a `ℚ̄_ℓ`-sheaf `F` on a smooth connected curve `X` over `k`,
  the local monodromy `F_η̄` at every closed point `x` has rank equal to the generic rank
  `r(F)`. The rank at `x` is `r_x(F) = dim F_x̄`. Laumon notes that the integers `r_x(F)`, `s_x(F)`
  and `a_x(F)` depend only on the restriction of `F` to the henselian trait at `x`, not on the
  choices made. For a perverse sheaf `K`, Lemma (2.2.1.1) shows that `r_x(K) = r(K)` when
  `𝓗^0(K)_x = 0` and `𝓗^{-1}(K)` is lisse at `x`. For a lisse sheaf in degree `-1` this says
  that its stalk rank at `x` is its generic rank, which is `LisseStalkDimensionStatement` for one
  cohomology sheaf. It is stated here for the
  geometric stalks of the Weil realization, in which `stalkDimension` is defined.
- Laumon (2.2.1) computes the local monodromy at `x` on the henselian trait at `x`. Raynaud 1965,
  §2, p. 131, takes the completion `K_x` of the function field at the place `x`. A completion at
  a closed point of a curve over a finite field is a Laurent series field `κ((t))` (Serre, *Local
  Fields*, II §4, Theorem 2). `PointCompletionChoiceExistenceStatement` asserts that the data of
  `PointCompletionChoice` exist at every closed point. Its content is the clause of
  `LocalTermsStatement` that asserts `Nonempty (PointCompletionChoice X.left z)`.
- The independence of choices noted by Laumon in (2.2.1) includes the choice of the place of
  `K(X)^sep` above `z`, of the affine chart `W` and of the completion datum. This is
  `CompletionSwanIndependenceStatement`. Together with the existence statement it is the clause
  of `LocalTermsStatement` stating `lissePointSwan X.left ℓ U F z = completionSwan U ℓ F c.datum`
  for every choice `c`. The independence is stated for closed points of curves: there
  `PlaceCompletionDatum` describes the completion of a discrete valuation, which is unique.
- At a point where `F` is lisse, the local monodromy is unramified (Laumon (2.1.5), p. 154). An
  unramified, in particular tame, representation is purely of slope `0` and has Swan conductor
  `0` (Laumon (2.1.4), p. 154; Raynaud 1965, §1, Proposition 1(b), p. 131). This is
  `UnramifiedCompletionSwanStatement`; it gives the clause `s_z(K) = 0` of `LocalTermsStatement`
  on an open where all cohomology sheaves of `K` are lisse.
