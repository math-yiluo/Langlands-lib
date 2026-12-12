# Right `K ∩ M`-invariant multipliers and the opposite radical

For a parabolic pair `P` of a real reductive group `G` with maximal compact subgroup `K`, write
`S = Z_G(A) N` for `ParabolicPair.inducingSubgroup`, `M` for the zero Levi subgroup, `N̄` for the
opposite unipotent radical (`P.coverNbar (MonoidHom.id G)`) and `g = k(g) s(g)` for the chosen
decomposition `G = K S` (`P.compactPart`, `P.inducingPart`). The module collects the facts about
continuous functions on `K` that are right invariant under `K ∩ M`
(`ParabolicPair.compactInvariant`, the multipliers of `ParabolicPair.inductionMul`) used in
`TemperedOppositeNonvanishing`. All declarations are in the namespace
`Langlands.RealReductive.TemperedOpposite`.

## The coset space `G ⧸ S`

- `t2Space_quotient_inducingSubgroup`, `compactSpace_quotient_inducingSubgroup`: `G ⧸ S` is
  Hausdorff, since `S` is closed (`ParabolicPair.isClosed_inducingSubgroup`), and compact, since
  it is the image of `K` (`mk_compactPart`: `k(g) S = g S`).
- `eq_one_of_mem_coverNbar_of_mem_inducing`: `N̄ ∩ S = 1`. The opposite radical is the
  nilradical of the opposite pair, so its elements lie in the opposite contracting units, which
  meet the parabolic units only in `1`
  (`ParabolicPair.eq_one_of_mem_oppositeContractUnits_of_mem_parabolicUnits`).
- `injective_mk_coverNbar`, `continuous_mk_coverNbar`: the orbit map `n̄ ↦ n̄ S` from `N̄` to
  `G ⧸ S` is injective (from `N̄ ∩ S = 1`) and continuous.

## Right invariant functions and the decomposition `G = K S`

- `apply_compactPart_mul`: for `φ` right `K ∩ M`-invariant, `φ(k(k s)) = φ(k)` for `k ∈ K`,
  `s ∈ S`, because `k⁻¹ k(k s)` lies in `K ∩ S ⊆ K ∩ M`
  (`ParabolicPair.mem_zeroLeviSubgroup_of_mem_inducing`).
- `continuous_apply_compactPart`: for continuous right invariant `φ`, `g ↦ φ(k(g))` is continuous
  on `G`, although `k(g)` itself need not be: the multiplication map `K × S → G` is a quotient
  map (`ParabolicPair.isQuotientMap_compact_mul_inducing`) and the composite on `K × S` is
  `(k, s) ↦ φ(k)`.
- `quotientLift h`: for a real continuous `h` on `G ⧸ S`, the function `k ↦ h(k S)` on `K`, which
  is right `K ∩ M`-invariant (`quotientLift_mem_compactInvariant`) and satisfies
  `quotientLift h (k(g)) = h(g S)` (`quotientLift_compactPart`).

## Density of left-finite right invariant functions

- `rightAverage`: `b ↦ (k ↦ ∫_{K ∩ M} b(k m) dm)` for the normalized Haar measure of `K ∩ M`, a
  linear map on `C(K, ℂ)` that is right invariant (`rightAverage_mem_compactInvariant`), fixes
  right invariant functions (`rightAverage_of_mem`), does not increase the uniform norm
  (`norm_rightAverage_le`), commutes with left translations (`leftRegular_rightAverage`) and
  hence preserves left-finiteness (`isFiniteVector_rightAverage`).
- `exists_finite_compactInvariant_near`: every right invariant `φ ∈ C(K, ℂ)` is within any
  `δ > 0`, in the uniform norm, of a right invariant `ψ` whose left translates span a
  finite-dimensional space. Approximate `φ` by a left-finite `b`
  (`dense_finiteWeights_of_haar`, the uniform density of `K`-finite functions on a compact
  group, a form of the Peter–Weyl theorem) and take `ψ = rightAverage b`; then
  `‖ψ - φ‖ = ‖rightAverage (b - φ)‖ ≤ ‖b - φ‖`.

The auxiliary `toLeviCompact` views an element of `K` lying in `M` as an element of `K ∩ M`.

## Origin

The module is internal to the proof in `TemperedOppositeNonvanishing`. Its content is derived
from results already in the Library named above: the decomposition `G = K S`, the closedness of
`S`, the intersection of opposite contracting and parabolic units, and the density of
`K`-finite functions on `K`; averaging over `K ∩ M` on the right is the standard way to make an
approximation invariant without losing finiteness on the left.
