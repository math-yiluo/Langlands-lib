# Finiteness of nonabelian `H¹` of a compact group by dévissage

The module `Langlands.GroupTheory.ContinuousH1Finiteness` (namespace
`Langlands.GroupTheory.ContinuousH1`) develops the group-theoretic part of
Serre's proof that the Galois cohomology set `H¹(k, G)` of a linear algebraic
group over a local field of characteristic `0` is finite (J.-P. Serre,
*Galois cohomology*, Springer 1997, III §4.3, Theorem 4, with the dévissage of
I §5.5). Nothing here mentions fields or algebraic groups: the coefficients are
an abstract group `H` with an action `act : Γ →* MulAut H` of a topological
group `Γ`.

## Definitions

* `IsCocycle act b`: the cocycle identity `b(στ) = b(σ) · σ(b(τ))`.
* `HasFiniteH1 act`: there are finitely many functions `r 0, …, r (n - 1)`
  such that every locally constant cocycle `b` satisfies
  `b σ = g⁻¹ * r i σ * act σ g` for some `i` and `g : H`. This is the
  finiteness of the set of classes of locally constant cocycles, in exactly the
  form used by `Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteStatement`.
  The functions `r i` are not required to be cocycles.
* `IsSmooth act`: every orbit map `σ ↦ act σ g` is locally constant (each
  element of `H` has open stabilizer).
* `HasFiniteCocycles Γ`: for every finite group `W` in the universe of `H` and
  every smooth action on it, the set of locally constant cocycles is finite.
  For a profinite group this is Serre's property (F) in its strong form; for
  the absolute Galois group of a `p`-adic field it is the third conjunct of
  `Langlands.LocalField.FiniteGaloisCocyclesStatement`.
* `restrictAct`, `quotientAct`, `twistAct`: the action on a stable subgroup, on
  the quotient by a stable normal subgroup, and the action twisted by a cocycle,
  `σ ⋆ x = b(σ) σ(x) b(σ)⁻¹`.
* `kernelSubgroup` and `valueSubgroup`: the subgroup of `Γ` where a cocycle is
  trivial, respectively takes values in a stable subgroup.
* `IsUniquelyDivisible M`: every power map `x ↦ x ^ n` with `n ≠ 0` is
  bijective.
* `complementMulEquiv`: if `C = T·U` with `T ∩ U = 1` and `T` commuting with
  `C`, the composite `U → C → C ⧸ T` is an isomorphism.

## Results

* `hasFiniteH1_of_finite`: finite coefficients, from `HasFiniteCocycles`.
* `hasFiniteH1_of_subgroup`: if every class meets a stable subgroup `S`,
  finiteness for `S` gives finiteness for `H`.
* `hasFiniteH1_of_normal`: dévissage along a stable normal subgroup `A`
  (Serre, I §5.5, the twisting argument for the fibres of
  `H¹(Γ, H) → H¹(Γ, H ⧸ A)`): finiteness for `H ⧸ A`
  and for `A` with every action twisted by a cocycle gives finiteness for `H`.
  `hasFiniteH1_restrict_of_normal` is the same inside a stable subgroup `S`
  with `A ≤ S` normal in `S`; it is deduced through
  `Subgroup.subgroupOfEquivOfLe` and `HasFiniteH1.of_mulEquiv`.
* `hasFiniteH1_of_comm_uniquelyDivisible`: for commutative uniquely divisible
  coefficients and compact `Γ` every locally constant cocycle is a coboundary.
  The proof is the averaging argument: the cocycle is trivial on the open
  subgroup `kernelSubgroup`, of finite index `d`, and
  `exists_pow_eq_of_trivial_on` gives `a(σ)^d = P σ(P)⁻¹` for the product `P`
  of its values over `Γ ⧸ Δ`; take the `d`-th root of `P`.
* `hasFiniteH1_of_nilpotent`: nilpotent uniquely divisible coefficients have a
  single class, by induction along the upper central series
  (`Group.nilpotent_center_quotient_ind`), using the dévissage along the
  centre and the previous result for the centre
  (`IsUniquelyDivisible.center`, `IsUniquelyDivisible.quotient_center`). This
  is the role of unipotent groups in characteristic `0` in Serre's proof.
* `hasFiniteH1_of_torusLike`: Serre's argument for tori. Let `M` be
  commutative and divisible with finite `n`-torsion for every `n ≠ 0`, and
  suppose that the restriction of every locally constant cocycle to some fixed
  open subgroup `Δ` is a coboundary (Hilbert's Theorem 90 for a splitting
  field). With `n = [Γ : Δ]`, every cocycle is cohomologous to one with values
  in the finite `n`-torsion subgroup, and `hasFiniteH1_of_finite` applies.
* `hasFiniteH1_of_torusNormalizer`: the abstract form of Serre's proof. Let
  `N ⊇ C ⊇ T` and `U ≤ C` be stable subgroups of `H` such that `C` and `T`
  are normalized by `N`, `T` commutes with `C`, `C = T·U` with `T ∩ U = 1`,
  `N ⧸ C` is finite, `U` is nilpotent and uniquely divisible, `T` is
  divisible with finite `n`-torsion, and there is an open subgroup `Δ₀` such
  that for each open subgroup `Δ ≤ Δ₀` every locally constant `T`-valued
  function satisfying the cocycle identity on `Δ` is a coboundary on `Δ`.
  If every locally constant cocycle is cohomologous to an `N`-valued one, then
  `HasFiniteH1 act` holds. In Serre's proof `C` is a Cartan subgroup of the
  identity component, `N` its normalizer, `T` its maximal torus and `U` its
  unipotent part, and the hypothesis on `N` is Springer's lemma (III §4.3,
  Lemma 6).

## Proof of `hasFiniteH1_of_torusNormalizer`

`hasFiniteH1_of_subgroup` reduces to `N`. `hasFiniteH1_restrict_of_normal`
for `C ≤ N` leaves the finite quotient `N ⧸ C`, handled by
`hasFiniteH1_of_finite`, and `C` with the action twisted by an `N`-valued
cocycle `b`. Since `N` normalizes `C` and `T`, both stay stable under the
twisted action. A second application, for `T ≤ C`, leaves the quotient
`C ⧸ T`, isomorphic to `U` by `complementMulEquiv` and therefore nilpotent and
uniquely divisible (`Group.nilpotent_of_mulEquiv`,
`IsUniquelyDivisible.of_mulEquiv`), handled by `hasFiniteH1_of_nilpotent`; and
`T` with the action twisted once more by a `C`-valued cocycle `b'`. On the open
subgroup `Δ = Δ₀ ⊓ valueSubgroup b C` both twists are trivial on `T`, because
`b δ` and `b' δ` lie in `C`, which commutes with `T`; so the hypothesis on
`Δ₀` provides the input of `hasFiniteH1_of_torusLike`.
