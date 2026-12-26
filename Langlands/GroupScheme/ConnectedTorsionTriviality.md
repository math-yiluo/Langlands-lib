# Torsion points over connected test schemes

The module `Langlands.GroupScheme.ConnectedTorsionTriviality` proves a rigidity statement
for torsion of smooth commutative group schemes. Torsion of order invertible on the base is
étale, so its unit section is open and closed. A torsion point over a connected test scheme
therefore lies entirely in the unit section as soon as one of its values does.

## Results

### `eq_one_of_pow_eq_one_of_connected_test`

Let `S` be a scheme and `G` a commutative group object in `Over S` whose structure morphism is
smooth and separated. Let `m` be a natural number that is a unit in `Γ(S, ⊤)`. Let `T` be an
object of `Over S` whose underlying scheme is connected, and let `y : T ⟶ G.X` be a point
with `y ^ m = 1`. Suppose that there is a section `a : 𝟙_ (Over S) ⟶ T` with `a ≫ y = 1`.
Then `y = 1`.

#### Proof

1. *Torsion is étale.* Let `E = torsion G m`, with inclusion `ι` into `G`
   (`Langlands/AbelianScheme/Torsion.lean`). Since `m` is a unit on the base, `E` is étale
   over `S` by `torsion_etale_of_smooth` (module `Langlands.GroupScheme.SmoothTorsionEtale`).
2. *The unit section is clopen.* The unit section of `E` is a section of an étale morphism,
   hence an open immersion by `isOpenImmersion_of_etale_section`
   (module `Langlands.GroupScheme.GenericKernelTorsionTriviality`). `E` is separated over `S`,
   since its structure morphism is `ι` followed by the separated structure morphism of `G`.
   The composite of the unit section with this structure morphism is the identity, so the
   unit section is also a closed immersion (`IsClosedImmersion.of_comp`).
3. *Lifting to the torsion.* Since `y ^ m = 1`, `y = σ ≫ ι` for a point `σ : T ⟶ E.X`
   (`exists_torsion_lift_iff_pow`). Since `ι` is a monomorphism and `a ≫ y = 1`, we get
   `a ≫ σ = 1`.
4. *Connectedness.* The preimage under `σ` of the image of the unit section is open and
   closed in `T`. It contains the image of `a`, so it is nonempty. Since `T` is connected,
   it is all of `T`. Thus `σ` has image in the unit section, and `σ = 1` by
   `eq_one_of_range_subset_unit`. Hence `y = 1`.

The argument follows the proof of `eq_one_of_pow_eq_one_of_comp_eq_one` in
`Langlands.GroupScheme.GenericKernelTorsionTriviality`. There a generization argument plays
the role that connectedness of the test scheme plays here.
