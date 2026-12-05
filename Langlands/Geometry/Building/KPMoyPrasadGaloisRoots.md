# Coefficient conjugation on the root blocks of the product comparison

Let `F` be a nonarchimedean local field with maximal unramified extension
`K`, let `L` be an apartment lift of an unramified comparison torus, and let
`x` be an apartment point. For an indivisible relative root `a` write
`U_{a,x,r}` for the root filtration subgroup at the lifted point `e x` and
`U_{2a,x,r}` for its doubled-root factor (trivial when `2a` is not a
relative root). The root block of `a` at depth `r` is their product.

This module proves the root-block premise of
`moyPrasadGalois_of_representatives` (module `KPMoyPrasadGaloisProduct`)
for a specified product comparison `φ`. It assumes a representative formula
for the specified root comparisons: on every factorization `g = v w` with
`v ∈ U_{a,x,r}` and `w ∈ U_{2a,x,r}`, the comparison sends `g` to the class
of `θ_a(v) + θ'_a(w)`, and this sum lies in the root-block Lie lattice.
Here `θ_a` is a block vector coordinate (`IsBlockVectorLie`) and
`θ'_a(w)` is a tangent with the unmodified torus commutator property at
`2a` (`IsTorusCommutatorTangent` with `⊥`). The module does not prove this
formula.

## Coefficient conjugation of the coordinates

The section `Transport` works over a field extension `K/k`, a `k`-torus `T`
and a homomorphism `i : T → G` of group schemes over `k`, and lets
`σ ∈ Aut(K/k)` act on the characters of `T_K` by
`characterLattice.galoisRepresentation`. It follows the private lemmas
`galois_mem_indivisibleRoots`, `blockVectorLie_galois` and
`vectorLie_galois_of_bot` of the module `KPUnramifiedRootBlockGaloisProof`,
stated here in the form used below.

- `galoisRepresentation_mem_indivisibleRoots`: `σ` sends indivisible
  relative roots to indivisible relative roots. Membership in the roots is
  `mem_roots_galois_iff`; indivisibility follows by applying `σ⁻¹` to a
  relation `σ a = m • c`.
- `blockVectorLie_galois_eq`: assume that `G_K` is smooth, that `T_K` is
  split, and that the conjugate character `b = σ a` is nonzero and `2b`
  has no higher multiples among the roots. Let `θ_a` and `θ_b` be block
  vector coordinates at `a` and at `b`. If `g` lies in the root group of
  `a` and its conjugate `σ g` in the root group of `b`, then
  `σ θ_a(g) = θ_b(σ g)`. This is
  `IsTorusCommutatorTangent.galois_eq_of_double` applied to the doubled
  torus commutator properties of the two coordinates.
- `rootTangent_galois_eq_of_bot`: assume that `T_K` is split and that the
  conjugate character `b = σ a` is nonzero. If `X` has the unmodified torus
  commutator property for `(a, g)` and `Y` has it for `(b, σ g)`, then
  `Y = σ X` (`IsTorusCommutatorTangent.galois_eq_of_bot`).

The hypotheses on `T_K` and `b` are needed for these equalities, not only
for the transport of the commutator property: at the trivial character the
test equation of the commutator property only forces the test map to kill
the dual-number infinitesimal, so the property can hold for distinct
tangents (for example at the identity of the multiplicative group). The
two Galois lemmas (module `RootPointLieGalois`) transport the property and
then apply `IsTorusCommutatorTangent.eq_of_bot` and
`IsTorusCommutatorTangent.eq_of_double` (module
`RootPointLieTorusCommutator`), which obtain a faithfully flat test from
the split torus and the nonzero character; `eq_of_double` also uses
smoothness.

## Root blocks

- `MaximalUnramified.BuildingData.exists_mul_eq_of_mem_rootBlockSubgroup`
  and `mul_mem_rootBlockSubgroup`: an element of the root block is a
  product `v w` with `v ∈ U_{a,x,t}` and `w ∈ U_{2a,x,t}`, and every such
  product lies in it (`rootBlockSubgroup_eq_filtrationBlockSubgroup`).
- `doubleFiltration_le_rootGroupPoints`: the doubled-root factor lies in
  the root group of `2a`.
- `IsMoyPrasadProductHom.exists_root_formula`: if the specified root
  comparison of a product comparison `φ` at `a` satisfies the
  representative formula above, then so does `φ` on the factorizations of
  points of the depth group, with representatives in the depth-`r` Lie
  lattice. The root-block Lie lattice is contained in the depth-`r` lattice,
  and the root clause of `IsMoyPrasadProductHom` identifies the two classes.

## Coefficient conjugation on the lifted apartment

- `galoisIndivisibleRoot σ a` is the indivisible root `σ a` of the lifted
  apartment, and `galoisIndivisibleRoot_val` computes its value.
- `rationalConjugate_mem_filtration_galoisIndivisibleRoot` and
  `rationalConjugate_mem_doubleFiltration`: `σ` carries `U_{a,e y,v}` into
  `U_{σa,e y,v}` and `U_{2a,e y,v}` into `U_{2σa,e y,v}`. The first is
  `ApartmentLift.rationalConjugate_mem_filtration`. For the second, `σ`
  sends `2a` to `2 σa`; if `2a` is a root then so is `2 σa`
  (`mem_roots_galois_iff`) and the first statement applies; otherwise the
  factor is trivial.
- `galois_rootCoordinates_eq`: for `v ∈ U_{a,e y,r}` and
  `w ∈ U_{2a,e y,r}`, the coordinates at `σ a` of `σ v` and `σ w` sum to
  `σ (θ_a(v) + θ'_a(w))`. The hypotheses of the two equality lemmas come
  from the building data of the lift: `G_K` is smooth because it is
  connected reductive, the lifted torus is a maximal split torus, `σ a` is
  a root and hence nonzero, and so is its double `2 σa = σ(2a)`
  (`nsmul_ne_zero` for the split torus). Relative roots have no multiples
  `n • b` with `n ≥ 3` (`nsmul_not_mem_of_three_le` of the relative root
  system), so `2 σa` has no higher multiples among the roots. Then
  `blockVectorLie_galois_eq` handles the block vector coordinates and
  `rootTangent_galois_eq_of_bot` at the character `2a` the doubled-root
  coordinates, and `σ` is additive on the Lie algebra.
- `galois_root_representatives`: assume the representative formula for the
  specified root comparisons at every indivisible root. Then for every
  `σ`, every indivisible root `a` and every `g` of the depth group in the
  root block of `a`, there are depth-`r` representatives `X` of `φ g` and
  `Y` of `φ (σ g)` with `Y = σ X`. Factor `g = v w`; then
  `σ g = (σ v)(σ w)` is a factorization in the root block of `σ a`, and the
  formulas at `a` and at `σ a`, with `galois_rootCoordinates_eq`, give the
  two representatives.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The proof of Theorem 13.5.1 (printed pp. 474–476, PDF pp. 505–507) builds
the comparison on the torus factor and on the root blocks, and uses its
equivariance over `K` in the descent to `F`. This module uses only the
representative formula above. For multipliable roots the specified
comparison supplying that formula uses the unitary coordinates of (C.4.1)
rather than the printed congruence step; see the source account of
`KPMoyPrasadGaloisRootFormula`.
