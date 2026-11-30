# The reduction of the ℓ-adic Grothendieck–Ogg–Shafarevich formula

The module `Langlands.Correspondence.Laumon.AdicEulerPoincareReduction`, namespace
`Langlands.Henniart.Laumon`, proves `AdicEulerPoincareReductionStatement` (module
`Langlands.Correspondence.Laumon.AdicEulerPoincareInputs`). This is the implication

`TorsionEulerPoincareStatement → LocalTermsStatement → ZeroExtensionLocalTermsStatement →
LisseTorsionModelStatement → CurveLocalizationEulerCharacteristicStatement →
AdicEulerPoincareStatement`,

in one universe `u`. The theorem `adicEulerPoincareReduction` proves it. The target is Laumon's
Théorème (2.2.1.2) (Laumon 1987, p. 156): on a proper smooth integral curve `X` over a finite
field `k`, with `ℓ ≠ char k`, it gives the compact-support formula for a lisse sheaf on a
nonempty open `U` and the formula for a constructible complex on `X`. The proof is bookkeeping
with finite sums. All the cohomological content is in the five hypotheses.

## Declarations

| Declaration | Statement |
| --- | --- |
| `finsum_pred_eq_sum` (private) | if `{a | p a}` is finite, `∑ᶠ (a) (_ : p a), f a` is the sum over its `toFinset` |
| `regroup` (private) | the identity of real numbers used to regroup the formula for complexes |
| `lisseEulerPoincare_of_inputs` | `TorsionEulerPoincareStatement` and `LisseTorsionModelStatement` give the first clause of `AdicEulerPoincareStatement` |
| `complexEulerPoincare_of_inputs` | the five inputs give the second clause |
| `adicEulerPoincareReduction` | `AdicEulerPoincareReductionStatement` |

## The identity `regroup`

For finite sets `I` and `S`, real functions `ε, ρ` on `I`, `sw` on `I × S`, `d, r` on `S`, and a
real number `A`,

`Σ_{i∈I} ε_i (ρ_i (A − Σ_{z∈S} d_z) − Σ_{z∈S} d_z sw_{i,z}) + Σ_{z∈S} d_z r_z
 = (Σ_i ε_i ρ_i) A − Σ_{z∈S} d_z ((Σ_i ε_i ρ_i) + Σ_i ε_i sw_{i,z} − r_z)`.

The proof expands both sides with `Finset.mul_sum`, `Finset.sum_mul`, `Finset.sum_sub_distrib`
and `Finset.sum_add_distrib`. It exchanges the double sum with `Finset.sum_comm` and finishes
with `ring`.

## Lisse sheaves: `lisseEulerPoincare_of_inputs`

Let `X` be proper, `U` a nonempty open and `F` a lisse sheaf on `U`. The first clause of
`LisseTorsionModelStatement` gives a finite field `Λ` with `ringChar Λ = ℓ` and a finite locally
constant sheaf `F₀` of `Λ`-modules on `U`. `F₀` has the rank of `F`, the compact-support Euler
characteristic of `F`, and the Swan conductor of `F` at every completion choice. Since
`ringChar k ≠ ℓ`, `ringChar Λ ≠ ringChar k`, so `TorsionEulerPoincareStatement` applies to `F₀`
and gives the formula
`χ_c(U_k̄, F₀) = rank(F₀) · χ_c(U_k̄, Λ) − Σ_{z ∉ U} deg(z) · sw_z(F₀)`.

`torsionPointSwan Λ U F₀ z` and `lissePointSwan X ℓ U F z` are defined by the same case split. If
there is a `PointCompletionChoice` at `z`, both take the conductor computed with the same chosen
completion datum, and the model gives their equality. Otherwise both are `0`. So the two point
Swan conductors agree at every point. Rewriting with the equalities of Euler characteristics and
ranks, with the second clause of `LisseTorsionModelStatement`
(`χ_c(U_k̄, Λ) = χ_c(U_k̄, ℚ̄_ℓ)`), and with the formula for `F₀` gives the first clause of the
target.

## Constructible complexes: `complexEulerPoincare_of_inputs`

Let `X` be proper and `K` a constructible complex on `X`. Write `G_i = 𝓗^i K`
(`curveCohomologySheaf ℓ X K i`), `ρ_i` for the dimension of the generic geometric stalk of
`G_i`, and `A = χ_c(X_k̄, ℚ̄_ℓ)`. A proper smooth integral curve has the hypotheses
(`LocallyOfFiniteType`, `IsSeparated`, `QuasiCompact`) of the other inputs, and Lean finds them
from `IsProper` by instance search.

1. **The open and its complement.** The third clause of
   `CurveLocalizationEulerCharacteristicStatement` gives a nonempty open `U` on which every
   `G_i` is lisse. Its first clause gives the finiteness of the set of closed points outside `U`;
   let `S` be this set as a `Finset`. It also gives
   `χ_c(U_k̄, ℚ̄_ℓ) = A − Σ_{z∈S} deg(z)`.
2. **The finite index set.** `LocalTermsStatement` says that `{i | ρ_i ≠ 0}` is finite and that
   for each point `z`, `{i | sw_z(G_i) ≠ 0}` is finite. Let `I` be the union of the first set
   with the second sets for `z ∈ S`. Outside `I`, `ρ_i = 0` and `sw_z(G_i) = 0` for `z ∈ S`.
3. **Each extension by zero.** For each `i`, let `F_i` be the restriction of `G_i` to `U`, a
   lisse sheaf. The last clause of `ZeroExtensionLocalTermsStatement` gives
   `χ_c(X_k̄, j_! F_i) = χ_c(U_k̄, F_i)`. The lisse case and step 1 then give
   `χ_c(U_k̄, F_i) = rank(F_i) · (A − Σ_{z∈S} deg(z)) − Σ_{z∈S} deg(z) · sw_z(F_i)`. The second
   clause of the localization gives `rank(F_i) = ρ_i`. `LocalTermsStatement` gives
   `sw_z(F_i) = sw_z(G_i)`, since the Swan term of a sheaf is computed on any nonempty open where
   it is lisse. So
   `χ_c(X_k̄, j_! F_i) = ρ_i (A − Σ_{z∈S} deg(z)) − Σ_{z∈S} deg(z) · sw_z(G_i)`, and this is
   `0` for `i ∉ I`.
4. **Finite sums.** By step 3, the support of `i ↦ (−1)^i χ_c(X_k̄, j_! F_i)` lies in `I`. The
   decomposition of the third localization clause then becomes
   `χ_c(X_k̄, K) = Σ_{i∈I} (−1)^i χ_c(X_k̄, j_! F_i) + Σ_{z∈S} deg(z) · r_z(K)`. In the same way,
   `genericRank ℓ X K = Σ_{i∈I} (−1)^i ρ_i`, and `s_z(K) = Σ_{i∈I} (−1)^i sw_z(G_i)` for
   `z ∈ S`. These are `finsum_eq_sum_of_support_subset`.
5. **The conductor sum.** For a closed point `z ∈ U`, `LocalTermsStatement` gives
   `r_z(K) = r(K)` and `s_z(K) = 0`, so `a_z(K) = r(K) + s_z(K) − r_z(K) = 0`. Hence
   `Σ_z deg(z) · a_z(K) = Σ_{z∈S} deg(z) · a_z(K)`.
6. **Regrouping.** Substituting steps 3–5 and applying `regroup` with `ε_i = (−1)^i`, `ρ_i`,
   `sw_{i,z} = sw_z(G_i)`, `d_z = deg(z)` and `r_z = r_z(K)` gives the second clause of the target
   for `K`.

## The theorem

`adicEulerPoincareReduction` introduces the five hypotheses and the data of the target. It
returns the pair formed by `lisseEulerPoincare_of_inputs` for every `U` and `F` and by
`complexEulerPoincare_of_inputs` for every `K`.

## Instances and axioms

The module removes the instances `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived` and adds the local instance
`Langlands.LocalField.Laurent.valuativeRel`, as `Langlands.Correspondence.Laumon.EulerPoincare`
does, so that every term elaborates as in the statements. The two theorems over curves raise
`synthInstance.maxHeartbeats` to `400000`, the value used for the statements.
`#print axioms adicEulerPoincareReduction` in the pinned environment reports only `propext`,
`Classical.choice` and `Quot.sound`.

## Source

Gérard Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), 131–210, `laumon-1987-fourier-weil`, SHA-256
`c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`: (2.2.1), the local terms
and their additivity, p. 155; Théorème (2.2.1.2), p. 156. The argument follows the derivation
in `Langlands/Correspondence/Laumon/AdicEulerPoincareInputs.md`.
