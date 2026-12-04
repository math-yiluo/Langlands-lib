# The group topology from a section that is multiplicative near the identity

The module `Langlands.Covering.LocalSectionTopology` builds a group topology on a group `E` from
a homomorphism `π : E →* G` to a topological group `G` and a section `sec` of `π` with two
properties:

- local multiplicativity: `sec (g * h) = sec g * sec h` for `(g, h)` in a neighborhood of
  `(1, 1)` in `G × G`;
- compatibility with conjugation: for each `x ∈ E`,
  `x * sec g * x⁻¹ = sec (π x * g * (π x)⁻¹)` for `g` in a neighborhood of `1` in `G`, which may
  depend on `x`.

Both are used. Without the second, the images under `sec` of the neighborhoods of `1` in `G` can
fail the conjugation axiom of a group neighborhood basis (for every `x ∈ E` and every image
`sec '' V` there is an image `sec '' W` with `x * sec '' W * x⁻¹ ⊆ sec '' V`), and then they are
not a neighborhood basis of `1` for any group topology on `E`. The module also shows that this is the only group topology for which `π`
is a local homeomorphism and the section is continuous at `1` (local multiplicativity forces
`sec 1 = 1`). The declarations are in the namespace `Langlands.Covering`. The module imports only
Mathlib.

Covers of real and complex Lie groups need such a construction. Over a nonarchimedean local
field, a central extension that splits over an open subgroup gets its topology from that splitting
(module `Langlands.Covering.KazhdanPatterson.LocalSplitTopology`). The group `G(ℝ)` has no small
open subgroups, but a section multiplicative on a neighborhood of `(1, 1)` serves the same
purpose.

## Setting

`E` and `G` are groups, `G` carries a topology making it a topological group, and `π : E →* G`
is a group homomorphism. No topology on `E` is given. `E` need not be a central extension and
the kernel of `π` is arbitrary.

## Declarations

- `sectionConjSubgroup π σ`, for a map `σ : G → E`: the subgroup of the `x ∈ E` such that
  `x * σ g * x⁻¹ = σ (π x * g * (π x)⁻¹)` for all `g` in some neighborhood of `1` in `G`.
  - Closure under products: if `x` and `y` qualify, then for `g` near `1` the element
    `π y * g * (π y)⁻¹` is near `1`, because conjugation is continuous in `G`, and the two
    identities compose.
  - Closure under inverses: apply the identity for `x` to `(π x)⁻¹ * g * π x`.
  - `mem_sectionConjSubgroup` unfolds membership.
  - `mem_sectionConjSubgroup_of_forall_commute`: if `σ` is a section of `π`
    (`π (σ g) = g`), every central element of `E` lies in this subgroup. Its image commutes
    with every `g = π (σ g)`, so both sides equal `σ g`.

  So, to obtain `sectionConjSubgroup π σ = ⊤`, it is enough to check the condition on a
  generating set of `E`.
- `LocalSectionData π`: a structure with four fields.
  - `sec : G → E`.
  - `projects`: `π (sec g) = g` for all `g`.
  - `eventually_mul`: `sec (g * h) = sec g * sec h` for all `(g, h)` in a neighborhood of `(1, 1)`
    in `G × G`.
  - `sectionConjSubgroup_eq_top`: `sectionConjSubgroup π sec = ⊤`.
- `LocalSectionData.eventually_conj`: the conjugation identity for every `x ∈ E` near `1`.
- `LocalSectionData.exists_mem_nhds_mul`: a single neighborhood `V` of `1` with
  `sec (a * b) = sec a * sec b` for `a, b ∈ V`. The neighborhood filter of `(1, 1)` is the
  product filter, and a product filter has a basis of squares `V ×ˢ V`.
- `LocalSectionData.sec_one`: `sec 1 = 1`, from `sec (1 * 1) = sec 1 * sec 1`.
- `LocalSectionData.exists_mem_nhds_inv`: `sec g⁻¹ = (sec g)⁻¹` for `g` near `1`, from
  `sec (g * g⁻¹) = sec g * sec g⁻¹` on `V ∩ V⁻¹`.
- `LocalSectionData.filterBasis`: the group filter basis (Mathlib's `GroupFilterBasis`) whose
  sets are the images `sec '' V` of the neighborhoods `V` of `1` in `G`. The axioms hold as
  follows.
  - Intersections: `sec '' (V ∩ W)` lies in `sec '' V ∩ sec '' W`.
  - Identity: `1 = sec 1` lies in every `sec '' V`.
  - Products: `sec '' (W ∩ N) * sec '' (W ∩ N) ⊆ sec '' V` when `W * W ⊆ V` and `sec` is
    multiplicative on `N`.
  - Inverses: `(sec g)⁻¹ = sec g⁻¹` for `g` near `1`.
  - Conjugation: for `x ∈ E`, the set `sec '' V` contains `x * sec g * x⁻¹` for `g` near `1`,
    because this element equals `sec (π x * g * (π x)⁻¹)` and `π x * g * (π x)⁻¹ ∈ V` for `g`
    near `1`.
- `LocalSectionData.topology`: the topology of this filter basis. The sets `sec '' V` form a
  basis of the neighborhoods of `1` in `E`; a neighborhood of `1` is any set containing one of
  them, so it need not lie in the range of `sec`.
  `LocalSectionData.isTopologicalGroup` states that it makes `E` a topological group (Mathlib's
  `GroupFilterBasis.isTopologicalGroup`).
- `LocalSectionData.nhds_one_eq_map_sec`: the neighborhood filter of `1` in `E` is the image under
  `sec` of the neighborhood filter of `1` in `G`: a subset of `E` is a neighborhood of `1` exactly
  when its preimage under `sec` is a neighborhood of `1` in `G`. `LocalSectionData.tendsto_sec`
  is one half of this: `sec g` tends to `1` in `E` as `g` tends to `1` in `G`. Since
  `sec 1 = 1`, this says that `sec` is continuous at `1`.
- `LocalSectionData.map_projection_nhds_one`: `π` maps the neighborhood filter of `1` in `E` onto
  that of `1` in `G`, since `π ∘ sec` is the identity.
- `LocalSectionData.continuous_projection` and `LocalSectionData.isOpenMap_projection`: `π` is
  continuous and open. For group homomorphisms between topological groups, both properties
  follow from the behavior of neighborhood filters at `1`.
- `LocalSectionData.isLocalHomeomorph_projection`: `π` is a local homeomorphism.
  - The range of `sec` is a neighborhood of `1` in `E`, and `π` is injective on it because
    `π ∘ sec` is the identity.
  - Let `U` be the interior of this range. For each `x ∈ E` the translate `x * U` is an open
    neighborhood of `x` on which `π` is injective.
  - The restriction of `π` to `x * U` is continuous, injective and open, hence an open embedding.
    Mathlib's `isLocalHomeomorph_iff_isOpenEmbedding_restrict` concludes.
- `LocalSectionData.tendsto_of_eventually_sec_eq`: let `f` be a map into `E` along a filter `l`.
  If `π ∘ f` tends to `1` and `f x = sec (π (f x))` eventually along `l`, then `f` tends to `1`
  for the topology of `LocalSectionData`. This is a way to prove that a homomorphism into `E` is
  continuous at the identity.
- `nhds_one_eq_map_section`: let `E` be a topological group such that `π` is continuous and
  injective on a neighborhood `U` of `1`. Let `σ` be a section of `π` such that `σ g` tends to
  the identity `1` of `E` as `g` tends to `1` in `G` (hypothesis
  `Tendsto σ (𝓝 1) (𝓝 1)`; continuity of `σ` at `1` alone does not suffice when `σ 1 ≠ 1`).
  Then the neighborhood filter of `1` in `E` is the image under `σ` of the neighborhood filter
  of `1` in `G`.
  - One inclusion is the hypothesis on `σ`.
  - For the other, `π` is continuous with `π 1 = 1`, so `σ (π y)` tends to `1` in `E` as `y`
    tends to `1` in `E`. Hence for `y` near `1` both `y` and `σ (π y)` lie in `U`. They have the
    same image under `π`, so `σ (π y) = y`.
  - Hence a set whose preimage under `σ` is a neighborhood of `1` contains every `y` near `1`.
- `LocalSectionData.eq_topology` (uniqueness): any group topology on `E` for which `π` is a
  local homeomorphism and `sec g` tends to `1` in `E` as `g` tends to `1` in `G` equals
  `LocalSectionData.topology`. Since `sec 1 = 1`, the hypothesis on `sec` is continuity at `1`.
  - A local homeomorphism is continuous and injective on an open neighborhood of `1`.
  - By `nhds_one_eq_map_section` and `nhds_one_eq_map_sec`, the two topologies have the same
    neighborhoods of `1`.
  - Two group topologies with the same neighborhoods of `1` are equal (Mathlib's
    `IsTopologicalGroup.ext`).

## Provenance

The construction applies the classical criterion that a filter basis at the identity, stable
under the group operations and conjugation, determines a group topology (Bourbaki, *General
Topology*, chapter III, §1). Mathlib formalizes it as `GroupFilterBasis` and cites this book.
The basis used here is the image under a local section. The module follows the pattern of
`Langlands.Covering.KazhdanPatterson.LocalSplitTopology`, with a section multiplicative near
`(1, 1)` in place of a splitting homomorphism over an open subgroup.

Brylinski and Deligne, *Central extensions of reductive groups by K₂*, Publ. Math. IHÉS 94
(2001), §10.1 and Construction 10.3 (printed p. 69), consider a local field `F` (`ℝ`, `ℂ`, or a
nonarchimedean one), an algebraic group `G` over `F` and a multiplicative `K₂`-torsor `E` on `G`.
It yields a central extension of `G(F)` by `K₂(F)`. Its push-out along the canonical map from
`K₂(F)` to `K₂^cont(F)`, the target of the universal locally constant symbol (trivial for `ℂ`,
the roots of unity of `F` with the Hilbert symbol otherwise), is a topological central extension
of `G(F)` by the finite discrete group `K₂^cont(F)`. The present module does not construct a
section for such a push-out. Once a section satisfying `LocalSectionData` is supplied, it gives
the group topology and shows that it is the only one for which the projection is a local
homeomorphism and the section is continuous at `1`.
