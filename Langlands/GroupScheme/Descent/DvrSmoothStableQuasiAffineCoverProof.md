# Stable quasi-affine covers of smooth group schemes with descent data over a DVR extension: proof

The module `Langlands.GroupScheme.Descent.DvrSmoothStableQuasiAffineCoverProof` proves the
proposition `Langlands.GroupScheme.Descent.DvrSmoothStableQuasiAffineCoverStatement` (module
`DvrSmoothStableQuasiAffineCoverStatement`) as the theorem
`Langlands.GroupScheme.Descent.dvrSmoothStableQuasiAffineCover`.

Let `R → R'` be a faithfully flat extension of discrete valuation rings in one universe `u`,
let `G` be a group scheme over `Spec R'` whose structure morphism is smooth, separated, locally
of finite type and quasi-compact, and let `D` be an actual Čech descent datum on `G` along
`p : Spec R' ⟶ Spec R`. Then every point `x` of `G` lies in an open `W` of `G` with
`D.source ⁻¹ᵁ W = D.target ⁻¹ᵁ W` (that is, `W` is stable under the datum) such that the
open subscheme `W` is quasi-affine. The open `W` produced by the proof is in fact affine.

## Sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`, file SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`; printed page `p` is PDF
page `p + 7`.

- §6.5 Theorem 1, printed p. 157, proved on printed pp. 159–162: the effectivity of descent
  data on smooth, separated group schemes of finite type (as torsors under themselves) along
  faithfully flat extensions of discrete valuation rings.
- §6.1 Theorem 6(b), printed p. 136: for `S` and `S'` affine and `S' → S` faithfully flat and
  quasi-compact, a descent datum on an `S'`-scheme `X'` is effective if and only if `X'` can
  be covered by quasi-affine (or, alternatively, affine) open subschemes stable under the
  datum. BLR remark that the only-if part is trivial.

The proposition proved here is the conjunction of these two results in the only-if
direction: the effectivity given by §6.5 Theorem 1 yields the stable cover of §6.1
Theorem 6(b).

## Proof

The theorem is `dvrSmoothStableQuasiAffineCover_of_descent` (module
`SolutionStableAffineOpens`) applied to `dvrSmoothGroupSchemeDescent :
DvrSmoothGroupSchemeDescentStatement` (module `DvrSmoothEffectivityProof`), both at the
universe `u`.

- `dvrSmoothGroupSchemeDescent` is the Library's proof of the group case of BLR §6.5
  Theorem 1: under the hypotheses above, which are exactly those of
  `DvrSmoothStableQuasiAffineCoverStatement`, the datum `D` has a solution `s`, a group scheme
  `s.obj` over `Spec R` with an isomorphism from its base change along `p` to `G` compatible
  with `D`. The page `DvrSmoothEffectivityProof.md` describes that proof.
- `dvrSmoothStableQuasiAffineCover_of_descent` carries out the trivial direction of BLR §6.1
  Theorem 6(b) for this solution, as described in `SolutionStableAffineOpens.md`. The map
  `Solution.toObj s : G ⟶ s.obj` (the inverse of the identification of the base change,
  followed by the projection to `s.obj`) satisfies `D.source ≫ s.toObj = D.target ≫ s.toObj`
  by the compatibility of `s` with `D` (`Solution.source_toObj`). Hence the inverse image
  `W = s.toObj ⁻¹ᵁ V` of any open `V` of `s.obj` is stable under `D`. The morphism `p` is a
  morphism of affine schemes, hence affine, so `s.toObj` is affine as a base change of `p`
  composed with an isomorphism. Taking for `V` an affine open of `s.obj` containing the image
  of `x`, the open `W` contains `x` and is affine. An affine scheme is quasi-affine (Mathlib's
  instance for `AlgebraicGeometry.Scheme.IsQuasiAffine`).

The four properties of the structure morphism of `s.obj` (smooth, separated, locally of finite
type, quasi-compact), which `DvrSmoothGroupSchemeDescentStatement` also asserts, are not used.
