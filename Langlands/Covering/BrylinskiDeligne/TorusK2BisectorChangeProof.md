# Change of bisector for the K₂ cover of a split torus

The module `Langlands.Covering.BrylinskiDeligne.TorusK2BisectorChangeProof`
proves the theorem
`Langlands.Covering.BrylinskiDeligne.TorusK2Cover.torusK2BisectorChange`, whose
type is the proposition
`Langlands.Covering.BrylinskiDeligne.TorusK2Cover.TorusK2BisectorChangeStatement`
of the module `Langlands.Covering.BrylinskiDeligne.TorusK2CoverStatement`, for
all universe levels `u` (of the field and the torus) and `v` (of the index type
of the basis). The theorem adds no hypothesis: the field, the split torus, the
quadratic form, the basis, its finite linearly ordered index type and the two
bisectors are arbitrary.

## The statement

Let `F` be a field, `T` a split torus over `F` (`hT : IsSplitTorus T.toGrp`)
with cocharacter lattice `Y` and group of points `T(F)`, `Q` an integral
quadratic form on `Y`, `D` and `D'` two bisectors of `Q`, and
`e : Module.Basis I ℤ Y` a basis indexed by a finite linearly ordered type `I`.
Write `c_D = cocycle hT D` for the cocycle of the cover `Extension hT D`, so
that `c_D(y(a), z(b)) = {a, b}^{D(y, z)}` on evaluated cocharacters. Let
`U = bisectorDifferenceUpper e D D'` be the bilinear form whose matrix in the
basis `e` is the strictly upper triangular part of the matrix of `D' − D`, and
`b = bisectorCochain hT e D D'` the cochain `x ↦ {x, x}_U` (the tensor symbol
of `U` and the Milnor symbol, evaluated on the diagonal) of the module
`Langlands.Covering.BrylinskiDeligne.TorusK2BisectorChange`. The statement
asserts

- `c_D(x, y) b(xy) = b(x) b(y) c_{D'}(x, y)` for all `x, y ∈ T(F)`, and
- the existence of a group isomorphism `f : Extension hT D ≃* Extension hT D'`
  with `(f x).left = x.left · b(x.right)` for every `x`, commuting with the
  projections `rightHom` to `T(F)` and equal to the identity on the kernel
  `MilnorK2 F` (`f (inl a) = inl a`).

## The proof

The module declares, besides the theorem, the public theorem
`TorusK2Cover.bisectorCochain_compatible` (the cochain identity) and the public
definition `TorusK2Cover.bisectorChangeEquiv` (the isomorphism), and the
private auxiliaries `symbolPairing`, `pointHom_ext`, `pairing_ext`,
`changePairing` and `bisectorChangeMapData`.

1. For a bilinear form `B` on `Y`, `symbolPairing hT B` is the tensor symbol
   `TorusSymbol.symbol hT B (MilnorK2.symbol F).toPairing` packaged as a
   pairing of homomorphisms `T(F) →* T(F) →* MilnorK2 F`, using its
   multiplicativity in each argument (`TorusSymbol.symbol_mul_left`,
   `TorusSymbol.symbol_mul_right`). Cocharacter evaluation
   `TorusSymbol.unitsTensorPointEquiv hT : Fˣ ⊗ Y ≃ T(F)` is an isomorphism, so
   induction on tensors shows that a homomorphism `T(F) →* MilnorK2 F` is
   determined by its values on the evaluated cocharacters `y(a)`
   (`pointHom_ext`); applied in each variable, a pairing is determined by its
   values on pairs `(y(a), z(b))` (`pairing_ext`).
2. Write `s = symbolPairing hT U` and `sᵗ` for its flip. The identity
   `symbolPairing hT D' = symbolPairing hT D · s · sᵗ` (`changePairing`) is
   checked on pairs of evaluated cocharacters, where by
   `TorusSymbol.symbol_cocharacterPoint` it reads
   `{a, b}^{D'(y, z)} = {a, b}^{D(y, z)} {a, b}^{U(y, z)} {b, a}^{U(z, y)}`.
   The sign law `SteinbergSymbol.swap` of `Langlands.KTheory.MilnorK2Laws`
   gives `{b, a} = {a, b}⁻¹`, so both sides are powers of `{a, b}`, and the
   exponents agree because `U(y, z) − U(z, y) = D'(y, z) − D(y, z)`, the value
   at `(y, z)` of `bisectorDifferenceUpper_sub_flip` (`U − Uᵗ = D' − D`). By
   step 1 the identity holds at all pairs of points.
3. The cocycle `c_D(x, y)` is by definition the value of
   `symbolPairing hT D.form` at `(x, y)`, and `b(x) = s(x, x)`. Since `s` is
   multiplicative in each argument, `b(xy) = b(x) b(y) s(x, y) s(y, x)`; with
   step 2, `c_{D'}(x, y) = c_D(x, y) s(x, y) s(y, x)`, and the two give the
   cochain identity `bisectorCochain_compatible` in the commutative group
   `MilnorK2 F`. Equivalently, the coboundary `b(x) b(y) b(xy)⁻¹` of the
   one-cochain `b` (for the trivial action) is the ratio
   `c_D(x, y) c_{D'}(x, y)⁻¹` of the two cocycles.
4. The cochain identity is exactly the compatibility condition of a map of
   normalized two-cocycles `NormalizedTwoCocycle.MapData` of
   `Langlands.GroupTheory.CocycleMap` from `c_D` to `c_{D'}` over the
   identities of `MilnorK2 F` and `T(F)`: the action
   `TorusSymbol.coefficientAction` of `T(F)` on `MilnorK2 F` is trivial, so
   the equivariance condition holds by definition and the compatibility
   condition `c_D(x, y) b(xy) = b(x) (x • b(y)) c_{D'}(x, y)` is the cochain
   identity as stated. `MapData.equivOfEquivs`
   turns this map into the isomorphism `bisectorChangeEquiv`, which sends
   `(k, x)` to `(k · b(x), x)`. Its kernel coordinate and its compatibility
   with the projections hold by definition (`rfl`), and
   `MapData.toMonoidHom_inl` gives `f (inl a) = inl a`.

The proof does not use the coordinate formula `bisectorCochain_eq_prod` for
the cochain, and it needs no hypothesis on the field.

## Sources

- Jean-Luc Brylinski and Pierre Deligne, *Central extensions of reductive
  groups by K₂*, Publ. Math. IHÉS 94 (2001), literature ID
  `brylinski-deligne-2001-central-extensions`. Printed p. 31 (one-based PDF
  p. 27): formula (3.9.3) attaches to a bilinear form `C` on `Y` the
  K₂-cocycle `x₁ ⊗ x₂ ↦ {pr₁* x₁, pr₂* x₂}`, whose class is the quadratic form
  `C(y, y)`; the computation just before it identifies the second cohomology
  with `coker(∧²X → X ⊗ X) = Sym²(X)`, the differential sending an
  alternating form `A` to `−A`; and 3.10 concludes that a multiplicative
  K₂-torsor on `T` is determined up to isomorphism by that quadratic form. So
  two bisectors `C`, `C'` of the same `Q` give isomorphic covers: their
  difference `C' − C` is alternating, hence the image under that differential
  of a degree-one element of `∧²X`, so the two cocycles have the same class.
- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for
  Brylinski–Deligne extensions*, Astérisque 398 (2018), literature ID
  `gan-gao-2018-langlands-weissman-program`, §2.6. Printed p. 200 (PDF
  p. 218) defines bisectors of `Q` and records, after Weissman, that for two
  bisectors `D₁`, `D₂` of `Q` there is a function `ξ : Y → Fˣ` with
  `ξ(y₁ + y₂) ξ(y₁)⁻¹ ξ(y₂)⁻¹ = (−1)^{D₁(y₁, y₂) − D₂(y₁, y₂)}`, so that "up
  to isomorphism, there is no loss of generality in fixing D (for a fixed
  Q)"; printed p. 201 (PDF p. 219) describes the cover of
  the torus for a bisector `D = Σ_i x₁^i ⊗ x₂^i` by the group law
  `(t₁, 1)(t₂, 1) = (t₁t₂, Π_i {x₁^i(t₁), x₂^i(t₂)})`, which is the cover
  `Extension hT D` on points.

The sources do not print the explicit cochain. Its choice through the ordered
basis is that of `Langlands.Covering.BrylinskiDeligne.TorusK2BisectorChange`:
the strictly upper triangular part `U` of `D' − D` is a bilinear lift of the
alternating form `D' − D` (`U − Uᵗ = D' − D`), and `b(x) = {x, x}_U` is the
resulting one-cochain `T(F) → MilnorK2 F`. Its coboundary
`b(x) b(y) b(xy)⁻¹` (for the trivial action) equals `c_D(x, y) c_{D'}(x, y)⁻¹`
on `T(F)`; that is the cochain identity of the statement. The statement
and the proof concern the
group `Extension hT D` built from the cocycle on `F`-points with `MilnorK2 F`
as kernel, not Brylinski–Deligne's Zariski sheaf K₂.
