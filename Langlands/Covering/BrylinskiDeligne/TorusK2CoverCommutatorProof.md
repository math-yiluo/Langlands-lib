# The commutator of the K₂ cover of a split torus

The module `Langlands.Covering.BrylinskiDeligne.TorusK2CoverCommutatorProof`
proves the theorem
`Langlands.Covering.BrylinskiDeligne.TorusK2Cover.torusK2CoverCommutator`,
whose type is exactly the proposition
`Langlands.Covering.BrylinskiDeligne.TorusK2Cover.TorusK2CoverCommutatorStatement`
of the module `Langlands.Covering.BrylinskiDeligne.TorusK2CoverStatement`, for
every universe `u`. The theorem adds no hypothesis: the field, the split torus,
the integral quadratic form and its bisector are arbitrary.

## The statement

Let `F : Type u` be a field, `T` a split torus over `F` with cocharacter
lattice `Y` and group of points `T(F)`, `Q` an integral quadratic form on `Y`
with polarization `B_Q(y, z) = Q(y + z) − Q(y) − Q(z)` (`polarization Q`), and
`D` a bisector of `Q`, an integral bilinear form with `D(y, y) = Q(y)`. In the
cover `1 → K₂(F) → Extension hT D → T(F) → 1` defined by the cocycle `c_D`
(`cocycle hT D`, the tensor symbol of `D` and the Milnor symbol
`(a, b) ↦ {a, b}`, so that `c_D(y(a), z(b)) = {a, b}^{D(y, z)}`), the
commutator `⁅x, y⁆ = x y x⁻¹ y⁻¹` of two elements is the image under the
inclusion `inl` of `K₂(F)` of the tensor symbol of `B_Q` and the Milnor symbol
at the two image points in `T(F)`. Here `K₂(F)` is `MilnorK2 F`.

## The proof

1. The private definition `symbolPairing hT B` packages the tensor symbol
   `TorusSymbol.symbol hT B (MilnorK2.symbol F).toPairing` of a bilinear form
   `B` on `Y` as a pairing of homomorphisms `T(F) →* T(F) →* K₂(F)`; it is
   multiplicative in each variable by `TorusSymbol.symbol_mul_left` and
   `TorusSymbol.symbol_mul_right`.
2. Cocharacter evaluation `TorusSymbol.unitsTensorPointEquiv hT` is an
   isomorphism `Fˣ ⊗ Y ≃ T(F)` sending `a ⊗ y` to the evaluated cocharacter
   `y(a)` (`TorusSymbol.cocharacterPoint y a`). Induction on tensors therefore
   shows that a homomorphism `T(F) →* K₂(F)` is determined by its values on
   the points `y(a)` (`pointHom_ext`), and, applying this in each variable
   (once to the flipped pairings), that a pairing `T(F) →* T(F) →* K₂(F)` is
   determined by its values on pairs `(y(a), z(b))` (`pairing_ext`).
3. On such a pair the quotient of the pairing of `D` by its transpose is
   `{a, b}^{D(y, z)} / {b, a}^{D(z, y)}`
   (`TorusSymbol.symbol_cocharacterPoint`). The sign law
   `SteinbergSymbol.swap` of `Langlands.KTheory.MilnorK2Laws` gives
   `{b, a} = {a, b}⁻¹`, so the quotient is `{a, b}^{D(y, z) + D(z, y)}`, and
   `Bisector.polarization_eq` (`B_Q = D + ᵗD`) turns the exponent into
   `B_Q(y, z)`, the value of the pairing of `B_Q` on the same pair. By step 2
   the pairing of `D` divided by its transpose is the pairing of `B_Q`
   (`commutatorPairing`).
4. Let `G` and `A` be abelian groups, with `G` acting trivially on `A`. In
   the extension of `G` by `A` defined by a normalized two-cocycle `c`, the
   commutator of two elements `x`, `y` with images `x̄`, `ȳ` in `G` is the
   inclusion of `c(x̄, ȳ) / c(ȳ, x̄)`
   (`NormalizedTwoCocycle.Extension.commutator_eq_inl_div` of
   `Langlands.GroupTheory.CocycleExtensionCommutator`, stated for
   `[CommGroup G]` and `[CommGroup A]`). The lemma needs `G` to be abelian:
   since `x̄ ȳ = ȳ x̄`, the products `x y` and `y x` have the same image in
   `G`. Without this hypothesis the identity fails. For example, the cocycle
   that is constantly `1` on the symmetric group `S₃` gives the direct product
   `A × S₃`, in which lifts of two non-commuting transpositions have a
   commutator outside `A`. The cover applies the lemma with `G = T(F)` and
   `A = K₂(F)`. The group `T(F)` of points of the commutative group scheme `T`
   is abelian, `K₂(F)` is abelian, and the action of `T(F)` on `K₂(F)` in the
   cover is trivial (the hypothesis holds by `rfl`). Also, `c_D(x̄, ȳ)` is by
   definition the pairing of `D` at `(x̄, ȳ)`. Evaluating step 3 at `(x̄, ȳ)`
   and applying `inl` gives the theorem.

No step uses a hypothesis on the field.

## Sources

J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
K₂*, Publ. Math. IHÉS 94 (2001), source
`brylinski-deligne-2001-central-extensions`, printed p. 33 (one-based PDF
p. 29):

- Proposition 3.13: the commutator of a central extension of a split torus
  `T` by K₂ is bimultiplicative and is the image of the bilinear form `B`
  associated with its quadratic form. Its proof writes the commutator as
  `(t₁, t₂) ↦ c(t₁, t₂) − c(t₂, t₁)` for a cocycle `c` attached to a form `C`
  with `C(y, y) = Q(y)`, and uses the anticommutativity of the product
  `K₁ × K₁ → K₂` and `B = C + ᵗC`;
- Corollary 3.14: for `B = Σ bᵢⱼ xᵢ ⊗ xⱼ` the commutator of
  `K₂(k) → E(k) → T(k)` is `(t₁, t₂) ↦ Σ bᵢⱼ {xᵢ(t₁), xⱼ(t₂)}`, which on
  `t₁ = y(a)`, `t₂ = z(b)` is `{a, b}^{B(y, z)}`.

The Lean proof follows the same computation on the `F`-points: steps 3 and 4
are the identities `comm = c(t₁, t₂) / c(t₂, t₁)`, `{b, a} = {a, b}⁻¹` and
`B_Q = D + ᵗD`, written multiplicatively; step 2 replaces the description of
the commutator by the image of `B` by the reduction to evaluated
cocharacters.

W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), source
`gan-gao-2018-langlands-weissman-program`, §2.6: printed p. 200 (PDF p. 218)
defines bisectors and notes `B_Q(y₁, y₂) = D(y₁, y₂) + D(y₂, y₁)`; printed
p. 201 (PDF p. 219) describes the cover of `T` for a bisector
`D = Σᵢ x₁ⁱ ⊗ x₂ⁱ` by the group law
`(t₁, 1)(t₂, 1) = (t₁ t₂, Πᵢ {x₁ⁱ(t₁), x₂ⁱ(t₂)})`, which is the cover
`Extension hT D` of the statement.
