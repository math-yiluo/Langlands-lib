# The projections `G → ⁰G` and `G → A_G` for groups of inner type

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group of inner type
(`hR : R.IsInnerType`). Part (i) of `SplitComponentProductStatement`, proved in the Library
as `splitComponentProduct`, says that the split component `A_G = R.splitComponent` is
central and that `(m, a) ↦ m a` is an isomorphism of topological groups
`⁰G × A_G ≃ₜ* G`. This is the decomposition `G = ⁰G × A_G` of Wallach 1988, 2.2.1–2.2.4,
printed pp. 48–49, and Borel–Wallach 2000, 0.3.1–0.3.2, printed p. 5, as cited in the module
`Langlands.Representation.RealReductive.SplitComponentProduct`.

## Contents

- `splitComponent_le_center`, `splitComponent_commute`: `A_G` is central.
- `zeroSplitEquiv hR : (R.zeroGroup × R.splitComponent) ≃ₜ* G`: a choice of the
  isomorphism of part (i), with `zeroSplitEquiv_apply` giving `(m, a) ↦ m a`.
- `zeroProjection hR : G →* R.zeroGroup` and `splitProjection hR : G →* R.splitComponent`:
  the two coordinates of the inverse isomorphism. Both are continuous
  (`continuous_zeroProjection`, `continuous_splitProjection`), and
  `g = zeroProjection g * splitProjection g = splitProjection g * zeroProjection g`.
  The lemmas `zeroProjection_mul`, `splitProjection_mul`, `zeroProjection_zeroGroup`,
  `splitProjection_zeroGroup`, `zeroProjection_splitComponent` and
  `splitProjection_splitComponent` compute them on products `m a`, on `⁰G` and on `A_G`.
- `eq_one_of_mem_zeroGroup_of_mem_splitComponent`: `⁰G ∩ A_G = 1`.
- `zeroGroup_zeroReductive`: for the real reductive group `R.zeroReductive hR` on `⁰G`
  (module `Langlands.Representation.RealReductive.ZeroReductive`), `⁰(⁰G) = ⁰G`, that is
  `(R.zeroReductive hR).zeroGroup = ⊤`; `mem_zeroGroup_zeroReductive` is its elementwise
  form.
- `zeroGroupHomeomorph`, `zeroGroupMeasurableEquiv`, `measurableEmbedding_zeroGroup_val`:
  the inclusion `(R.zeroReductive hR).zeroGroup → R.zeroGroup` is a homeomorphism, hence a
  measurable equivalence and a measurable embedding for the Borel structures.

## Proof of `⁰(⁰G) = ⁰G`

An element `m ∈ ⁰G` lies in `(R.zeroReductive hR).zeroGroup` when `χ(m)² = 1` for every
continuous homomorphism `χ : ⁰G → ℝˣ`. Given such `χ`, the composite
`χ ∘ zeroProjection : G → ℝˣ` is a continuous homomorphism of `G`; since `m ∈ ⁰G`, its value
at `m` squares to `1`, and `zeroProjection m = m`. So `χ(m)² = 1`. The proof uses only the
product decomposition, no Lie theory.

The homeomorphism `zeroGroupHomeomorph` is the identity on underlying elements of `G`, with
inverse `m ↦ ⟨m, mem_zeroGroup_zeroReductive hR m⟩`; `Homeomorph.toMeasurableEquiv` turns it
into a measurable equivalence for any Borel structures on the two subtypes.
