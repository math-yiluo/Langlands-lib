# Proof: Arthur's determinants on subspaces against Mœglin–Waldspurger's on quotients

Module `Langlands.Stabilization.Conventions.LeviQuotientProof` proves
`Langlands.Stabilization.Conventions.ArthurMWDeterminantStatement` as the theorem
`arthurMWDeterminant`.

## A determinant lemma

`det_restrict_eq_quotientDet`: let `e` be an endomorphism of a finite-dimensional real vector
space `V = A ⊕ B` that preserves `A` and `B`. Then `det(e|_A) = quotientDet B e`, the
determinant of `e` on `V/B`. The isomorphism `q : V/B ≃ A` of
`Submodule.quotientEquivOfIsCompl` has inverse `a ↦ a mod B`. Checking on the elements
`a mod B` gives `B.mapQ B e = q⁻¹ ∘ e|_A ∘ q`, and `LinearMap.det_conj` gives the equality.

## The spaces

- `toCenter_center`, `toCenter_eq_zero_iff`, `sub_toCenter_mem`: the projection to `a_{G⁰}`
  is the identity on `a_{G⁰}`, its kernel is `a_M^{G⁰}`, and `x − toCenter x ∈ a_M^{G⁰}`.
- `isCompl_arthurRelative_fixedSpace`: if `a_{G⁰}` is the direct sum of the image `R` and the
  kernel `N` of `Ad(θ) − 1`, then `a_M = a_M^G ⊕ a_G`.
  - Disjointness: an element `c ∈ N` of `a_G` lying in `a_M^G` satisfies
    `c = toCenter c ∈ R`, so `c ∈ R ⊓ N = 0`.
  - Spanning: write `toCenter x = r + k` with `r ∈ R`, `k ∈ N`. Then
    `x = (x − toCenter x + r) + k`, where the first term projects to `r ∈ R` and so lies in
    `a_M^G`, and `k ∈ a_G`.

## The action of `w − 1`

For `w` with `IsWeylAction`:

- `sub_one_center`: on `c ∈ a_{G⁰}`, `(w − 1) c = (Ad(θ) − 1) c`.
- `fixedSpace_le_comap`: `w − 1` maps `a_G` to `0`, since `a_G` is the kernel of
  `Ad(θ) − 1`.
- `center_le_comap`: `w − 1` maps `a_{G⁰}` into itself.

## The theorem

The three determinant identities are `det_restrict_eq_quotientDet` applied three times:

- in `V`, with `A = a_M^G` and `B = a_G`, using `isCompl_arthurRelative_fixedSpace`;
- in `V`, with `A = a_M^{G⁰}` and `B = a_{G⁰}`, using the field `isCompl` of
  `TwistedLeviSpaces`;
- in `a_{G⁰}`, with `e = Ad(θ) − 1`, `A = R` and `B = N`, using the hypothesis of the statement.
