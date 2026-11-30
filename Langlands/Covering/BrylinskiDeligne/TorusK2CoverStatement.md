# The commutator and change of bisector for split torus covers

The module `Langlands.Covering.BrylinskiDeligne.TorusK2CoverStatement` defines
two propositions about the cover of the points of a split torus by symbolic
Milnor K₂ constructed in `Langlands.Covering.BrylinskiDeligne.TorusK2Cover`.
The file states them and does not prove them. Both are in the namespace
`Langlands.Covering.BrylinskiDeligne.TorusK2Cover`.

## Setting

`F : Type u` is a field, with no hypothesis on its size or characteristic.
`T` is a `CommGroupScheme` over `Spec F` with `hT : IsSplitTorus T.toGrp`, `Y`
is its cocharacter lattice `cocharacterLattice T`, `T(F)` is the group of its
`F`-points, and `Q` is a `QuadraticForm ℤ Y`. Three objects are kept apart:

- the quadratic form `Q`;
- its polarization `B_Q = polarization Q`, the symmetric bilinear form
  `B_Q(y, z) = Q(y + z) − Q(y) − Q(z)`;
- a bisector `D : Bisector Q`, an integral bilinear form `D.form` on `Y`, in
  general not symmetric, with `D(y, y) = Q(y)`; then
  `D(y, z) + D(z, y) = B_Q(y, z)` (`Bisector.polarization_eq`). A quadratic
  form has in general many bisectors.

For a bisector `D`,

- `cocycle hT D` is the normalized two-cocycle on `T(F)` with values in
  `MilnorK2 F` given by the tensor symbol of `D.form` and the pairing
  `(a, b) ↦ {a, b}`; on evaluated cocharacters it is
  `c_D(y(a), z(b)) = {a, b}^{D(y, z)}` (`cocycle_cocharacterPoint`);
- `Extension hT D` is the group of pairs `x` with kernel coordinate
  `x.left : MilnorK2 F` and point `x.right : T(F)`, with the multiplication
  `(k, s)(k', s') = (k k' c_D(s, s'), s s')`;
- `groupExtension hT D` is the central extension
  `1 → MilnorK2 F → Extension hT D → T(F) → 1`, with `inl k = (k, 1)` and
  `rightHom x = x.right`.

So the cocycle and the cover depend on the bisector, not only on `Q`.

## `TorusK2CoverCommutatorStatement`

For every bisector `D` and all `x y : Extension hT D`, with
`E = groupExtension hT D`,

```
⁅x, y⁆ = E.inl (TorusSymbol.symbol hT (polarization Q) (MilnorK2.symbol F).toPairing
           (E.rightHom x) (E.rightHom y)).
```

Here `⁅x, y⁆ = x y x⁻¹ y⁻¹`. The right side is the inclusion of the tensor
symbol of the two image points for the bilinear form `B_Q` and the pairing
`(a, b) ↦ {a, b}`; on evaluated cocharacters `y(a)`, `z(b)` this symbol is
`{a, b}^{B_Q(y, z)}`. The right side involves `Q` only through `B_Q`, so the
statement says in particular that the commutator map
`T(F) × T(F) → MilnorK2 F` of the cover is the same for all bisectors of `Q`.
The statement has one universe parameter `u`.

## `TorusK2BisectorChangeStatement`

Let `e : Module.Basis I ℤ Y` be a basis indexed by a finite linearly ordered
type `I : Type v`, and let `D`, `D'` be bisectors of the same `Q`. The module
`Langlands.Covering.BrylinskiDeligne.TorusK2BisectorChange` defines
`b = bisectorCochain hT e D D' : T(F) → MilnorK2 F`: with `U` the bilinear form
`bisectorDifferenceUpper e D D'`, whose matrix in the basis `e` is the strictly
upper triangular part of the matrix of `D' − D` for the order of `I`, `b(x)` is
the tensor symbol of `(x, x)` for `U` and the pairing `(a, b) ↦ {a, b}`. The
statement is the conjunction of

1. the coboundary relation, for all points `x`, `y` of `T(F)`:
   `cocycle hT D (x, y) * b (x * y) = b x * b y * cocycle hT D' (x, y)`;
2. the existence of a group isomorphism
   `f : Extension hT D ≃* Extension hT D'` such that
   `(f x).left = x.left * b x.right` for every `x`, `f` commutes with the
   projections to `T(F)`, and `f` is the identity on the kernel `MilnorK2 F`.

For the multiplication above, the map `(k, s) ↦ (k b(s), s)` is multiplicative
exactly when the relation in clause 1 holds, so clause 2 names the isomorphism
that clause 1 provides.

The cochain `b`, hence the isomorphism `f` of clause 2, depends on the ordered
basis `(e, <)`: `U` is defined through the matrix of `D' − D` in that basis.
The statement fixes one ordered basis and asserts nothing about the
dependence of `b` or of `f` on it; in particular it asserts no independence of
the basis. The universe parameters are `u` (the field and the torus) and `v`
(the index type of the basis).

## Related results in the Library

The module `Langlands.Covering.BrylinskiDeligne.TorusCoverCentre` proves, for
the tensor-symbol extension `TorusSymbol.Extension hT D h` with an arbitrary
pairing `h` on `Fˣ`, that `⁅e, f⁆` is the inclusion of
`c(p e, p f) / c(p f, p e)`
(`TorusSymbol.commutator_eq_inclusion_commutatorPairing`), and, when
`h b a = (h a b)⁻¹` for all `a`, `b` and `D` is a bisector of `Q`, that this
quotient on evaluated cocharacters `y(a)`, `z(b)` is `h(a, b)^{B_Q(y, z)}`
(`commutatorPairing_cocharacterPoint_bisector`). The module
`Langlands.KTheory.MilnorK2LawsStatement` states, among other laws, the skew
symmetry `{a, b} {b, a} = 1` of Steinberg symbols over every field.

## Sources

J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by K₂*,
Publ. Math. IHÉS 94 (2001), source `brylinski-deligne-2001-central-extensions`:

- formula (3.9.3), printed p. 31 (one-based PDF p. 27), attaches to a bilinear
  form `C` on `Y` a cocycle on the split torus with values in K₂, which on
  points is the cocycle `cocycle hT D` above for `C = D`; by 3.10 on the same
  page the multiplicative K₂-torsor so defined has class the quadratic form
  `C(y, y)`;
- Proposition 3.13, printed p. 33 (PDF p. 29): the commutator of a central
  extension of `T` by K₂ is bimultiplicative and is the image of the bilinear
  form `B` associated with its quadratic form. Its proof computes the
  commutator as `(t₁, t₂) ↦ c(t₁, t₂) − c(t₂, t₁)` for a cocycle `c` attached
  to `C` with `C(y, y) = Q(y)`, and uses the anticommutativity of the product
  `K₁ × K₁ → K₂` and `B = C + ᵗC`;
- Corollary 3.14, printed p. 33: if `B = Σ b_{ij} x_i ⊗ x_j`, the commutator of
  `K₂(k) → E(k) → T(k)` is `(t₁, t₂) ↦ Σ b_{ij} {x_i(t₁), x_j(t₂)}`. For
  `t₁ = y(a)`, `t₂ = z(b)` this is `{a, b}^{B(y, z)}`, the value of the tensor
  symbol for `B_Q` in `TorusK2CoverCommutatorStatement`.

Brylinski–Deligne work with the Zariski sheaf K₂ and the extension of
`T(k)` by `K₂(k)` that a multiplicative torsor defines; the statements here
concern the group `Extension hT D` built directly from the cocycle on the
`F`-points, with `MilnorK2 F` in place of `K₂(F)`, and are the corresponding
assertions for it. Their convention `c(t₁, t₂) − c(t₂, t₁)` is, in
multiplicative notation, `x y x⁻¹ y⁻¹` for the multiplication of
`Extension hT D`.

W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), source
`gan-gao-2018-langlands-weissman-program`: §2.6, printed p. 200 (PDF p. 218),
defines bisectors and notes `B_Q(y₁, y₂) = D(y₁, y₂) + D(y₂, y₁)`; printed
p. 201 (PDF p. 219) writes the cover of `T` for a bisector
`D = Σ_i x₁^i ⊗ x₂^i` with the group law
`(t₁, 1)(t₂, 1) = (t₁ t₂, Π_i {x₁^i(t₁), x₂^i(t₂)})`. Printed p. 200 also
records, after Weissman, that for two bisectors `D₁`, `D₂` of `Q` there is a
function `ξ : Y → Fˣ` with
`ξ(y₁ + y₂) ξ(y₁)⁻¹ ξ(y₂)⁻¹ = (−1)^{D₁(y₁, y₂) − D₂(y₁, y₂)}`, a comparison
on the level of the extensions of `Y` by `Fˣ`.

## Provenance of the cochain

The explicit cochain of `TorusK2BisectorChangeStatement` is not printed in
these sources; it is derived from them. The forms `D` and `D'` have the same
diagonal `Q`, so `D' − D` vanishes on the diagonal and is alternating; its
matrix in the basis `e` is therefore `U − ᵗU` for the strictly upper
triangular part `U` (`bisectorDifferenceUpper_sub_flip` in
`Langlands.Covering.BrylinskiDeligne.TorusK2BisectorChange`). Writing `c_C` for
the tensor symbol of a bilinear form `C`, bimultiplicativity gives
`b(xy) = b(x) b(y) c_U(x, y) c_U(y, x)`, and the skew symmetry
`{a, b} {b, a} = 1` gives `c_{ᵗU}(x, y) = c_U(y, x)⁻¹`, hence
`c_{D'}(x, y) / c_D(x, y) = c_U(x, y) c_U(y, x)`. These two identities are
the relation of clause 1. In Brylinski–Deligne's terms this is the statement
that an alternating form, the image of `∧²X → X ⊗ X`, gives a coboundary
(the description `H² = coker(∧²X → X ⊗ X)`, printed p. 31); the choice of the
ordered basis is what makes the coboundary explicit.
