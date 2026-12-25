# Proof: Arthur's and Kottwitz–Shelstad's determinants `det(w − 1)`

Module `Langlands.Stabilization.Conventions.LeviDeterminantProof` proves
[`ArthurKSDeterminantStatement`](LeviDeterminantStatement.md) as the theorem
`Langlands.Stabilization.Conventions.arthurKSDeterminant`. The sources and the meaning of the
statement for Arthur's and Kottwitz–Shelstad's conventions are recorded on the statement's page:
Arthur, *The endoscopic classification of representations* (2013), §3.1, p. 126, and §3.2,
p. 136. The proof is linear algebra in the spaces of
[`TwistedLeviSpaces`](LeviDeterminant.md); it uses no input from that source beyond these
definitions.

All auxiliary lemmas are private to the module. The two determinant identities for invariant
subspaces come from the module
[`Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.DeterminantSplitting`](../../BaseChange/Unitary/SimilitudeOrbitalDescent/DeterminantSplitting.md):

- `Langlands.BaseChange.Unitary.det_restrict_sup`: if `p` and `q` are disjoint subspaces of a
  finite-dimensional space, each stable under an endomorphism `f`, and `p ⊔ q` is stable under
  `f`, then `det(f|_{p ⊔ q}) = det(f|_p) · det(f|_q)`;
- `Langlands.BaseChange.Unitary.det_restrict_congr`: the determinant of a restriction depends
  only on the subspace, so equal subspaces give equal determinants.

## The spaces

Write `toCenter` for the projection `a_M → a_{G⁰}` with null space `a_M^{G⁰}`
(`Submodule.projectionOnto`).

- `toCenter_center`, `toCenter_eq_zero_iff`: `toCenter` is the identity on `a_{G⁰}`, and its
  kernel is `a_M^{G⁰}`. Hence `x − toCenter x ∈ a_M^{G⁰}` for every `x` (`sub_toCenter_mem`).
- `arthurRelative_eq_sup`: `a_M^G = a_M^{G⁰} ⊔ a_{G⁰}^G`. If `x ∈ a_M^G`, then `toCenter x`
  lies in the image of `Ad(θ) − 1` by the definition of `a_M^G`, and
  `x = (x − toCenter x) + toCenter x` exhibits `x` in the sum. Conversely, `toCenter` maps
  `a_M^{G⁰}` to `0` and is the identity on `a_{G⁰}^G ⊆ a_{G⁰}`, so both summands lie in
  `a_M^G`. This is part 1 of the statement.
- `disjoint_relative_thetaRelative`: `a_{G⁰}^G ⊆ a_{G⁰}` (`thetaRelative_le_center`), and
  `a_{G⁰}` meets `a_M^{G⁰}` only in `0` because the two are complements. This is part 2.

## The action of `w − 1`

Let `w` satisfy `IsWeylAction`: it preserves `a_M^{G⁰}` and equals `Ad(θ)` on `a_{G⁰}`.

- `sub_one_center`: for `c ∈ a_{G⁰}`, `(w − 1) c = (Ad(θ) − 1) c`.
- `sub_one_relative`: `w − 1` preserves `a_M^{G⁰}`, since `w` does.
- `sub_one_thetaRelative`: `w − 1` preserves `a_{G⁰}^G`; by `sub_one_center` it sends
  `(Ad(θ) − 1) c` to `(Ad(θ) − 1)((Ad(θ) − 1) c)`. This is part 4.
- `sub_one_sup`, `sub_one_arthurRelative`: `w − 1` therefore preserves
  `a_M^{G⁰} ⊔ a_{G⁰}^G`, which equals `a_M^G` by `arthurRelative_eq_sup`. This is part 3.

## The determinants

Part 5 takes arbitrary invariance proofs `h₁`–`h₄` for the four restrictions.

- First identity. `det_restrict_congr` with `arthurRelative_eq_sup` replaces the restriction of
  `w − 1` to `a_M^G` by its restriction to `a_M^{G⁰} ⊔ a_{G⁰}^G`, and `det_restrict_sup`
  with `disjoint_relative_thetaRelative` gives
  `det(w − 1)_{a_M^G} = det(w − 1)_{a_M^{G⁰}} · det(w − 1)_{a_{G⁰}^G}`.
- Second identity, `det_thetaRelative`. Let `R ⊆ a_{G⁰}` be the image of `Ad(θ) − 1`.
  `Submodule.equivMapOfInjective` applied to the inclusion `a_{G⁰} → a_M` gives a linear
  isomorphism `e : R ≃ a_{G⁰}^G`. By `sub_one_center`, `(w − 1)|_{a_{G⁰}^G} ∘ e =
  e ∘ (Ad(θ) − 1)|_R`, so `(w − 1)|_{a_{G⁰}^G}` is the conjugate of `(Ad(θ) − 1)|_R` by `e`,
  and `LinearMap.det_conj` gives
  `det(w − 1)_{a_{G⁰}^G} = det(Ad(θ) − 1)_{a_{G⁰}^G}`.

`arthurKSDeterminant` assembles these results. Its axioms are `propext`, `Classical.choice`
and `Quot.sound`.
