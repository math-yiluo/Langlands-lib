# The n-fold cover of the points of a split torus over a nonarchimedean local field

The module `Langlands.Covering.BrylinskiDeligne.LocalTorusCover` constructs
the covering torus of a split torus over a nonarchimedean local field: the
central extension of `T(F)` by `μₙ(F)` given by the Hilbert symbol and a
bisector. It proves the defining relations of this extension, maps the cover
of `T(F)` by K₂(F) onto it, and identifies it with the push-out of that cover
along the Hilbert symbol. All declarations are in the namespace
`Langlands.Covering.BrylinskiDeligne.LocalTorusCover`.

## Setting

- `F : Type u` is a nonarchimedean local field (`IsNonarchimedeanLocalField F`),
  of equal or mixed characteristic; `n : ℕ` is positive (`[NeZero n]`) and
  `hζ : (primitiveRoots n F).Nonempty`.
- `(a, b)ₙ = hilbertNormResidue hζ a b ∈ rootsOfUnity n F` is the arithmetic
  Hilbert norm-residue symbol of degree `n` (module
  `Langlands.KTheory.HilbertNormResidue`), and
  `hilbertNormResidueSteinbergSymbol hζ` is the same symbol as a Steinberg
  symbol (module `Langlands.KTheory.HilbertNormResidueMilnorK2`).
- `T` is a `CommGroupScheme` over `Spec F` with `hT : IsSplitTorus T.toGrp`,
  `Y = cocharacterLattice T`, `Q` is a quadratic form on `Y` with polarization
  `B_Q = polarization Q`, and `D : Bisector Q`.

These are the only hypotheses. There is none on the residue characteristic,
and `n` is not assumed to be the number of roots of unity of `F`.

## The cover

- `hilbertPairing hζ : Fˣ →* Fˣ →* rootsOfUnity n F` is the Hilbert symbol as a
  curried pairing, `(hilbertNormResidueSteinbergSymbol hζ).toPairing`;
  `hilbertPairing_apply` evaluates it and `hilbertPairing_eq` identifies it
  with `hilbertNormResiduePairing hζ`.
- `Cover hζ hT D` is `TorusSymbol.Extension hT D.form (hilbertPairing hζ)`: the
  set `μₙ(F) × T(F)` with the multiplication twisted by the tensor symbol of
  `D` and the Hilbert symbol (module `Langlands.GroupScheme.Torus.TensorSymbol`).
- `groupExtension hζ hT D` is the exact sequence
  `1 → μₙ(F) → Cover → T(F) → 1` as a Mathlib `GroupExtension`, whose maps are
  `TorusSymbol.inclusion` and `TorusSymbol.projection`
  (`groupExtension_inl`, `groupExtension_rightHom`). The theorem `central`
  says that the image of `μₙ(F)` is central.
- `sectionMap hζ hT D` is the distinguished section `x ↦ (1, x)` as a
  `GroupExtension.Section`; its underlying map is `TorusSymbol.sectionMap`
  (`sectionMap_apply`), and `sectionMap_one` says that it sends `1` to `1`.

## Relations

Write `s` for `sectionMap` and `y(a)` for the evaluated cocharacter
`TorusSymbol.cocharacterPoint y a`. The element `ζ ∈ μₙ(F)` stands for its
image `(groupExtension hζ hT D).inl ζ` in the cover.

- `sectionMap_cocharacterPoint_mul`:
  `s(y(a)) s(z(b)) = (a, b)ₙ^{D(y, z)} · s(y(a) z(b))`.
- `sectionMap_mul_same_unit`:
  `s(y(a)) s(z(a)) = (a, a)ₙ^{D(y, z)} · s((y + z)(a))`.
- `sectionMap_mul_same_cocharacter`:
  `s(y(a)) s(y(b)) = (a, b)ₙ^{Q(y)} · s(y(ab))`.
- `commutator_cocharacterPoint`: for any `e`, `f` in the cover projecting to
  `y(a)` and `z(b)`, `⁅e, f⁆ = (a, b)ₙ^{B_Q(y, z)}`.

The first is `TorusSymbol.sectionMap_mul` together with the value
`(a, b)ₙ^{D(y, z)}` of the tensor symbol on evaluated cocharacters
(`TorusSymbol.symbol_cocharacterPoint`). The second and third rewrite its
right-hand side: the second by the additivity `(y + z)(a) = y(a) z(a)` of
evaluation in the cocharacter, proved by a private lemma from the
identification of `T(F)` with `Fˣ ⊗ Y` (`TorusSymbol.unitsTensorPointEquiv`);
the third by the multiplicativity of `y` and `D(y, y) = Q(y)`
(`Bisector.diagonal`). The commutator formula is
`TorusSymbol.commutator_cocharacterPoint`, whose skew-symmetry hypothesis
`(b, a)ₙ = (a, b)ₙ⁻¹` is `SteinbergSymbol.swap` (module
`Langlands.KTheory.MilnorK2Laws`) for the Hilbert symbol, followed by
`B_Q(y, z) = D(y, z) + D(z, y)` (`Bisector.polarization_eq`). Since `B_Q` need
not vanish modulo `n`, the cover is not commutative in general.

## Relation with the cover by K₂

- `hilbertNormResidue_surjective`: the Hilbert homomorphism
  `MilnorK2.hilbertNormResidue hζ : MilnorK2 F →* rootsOfUnity n F` is
  surjective. Already the symbols `{a, π}` reach every `n`-th root of unity,
  for the uniformizer `π = localUniformizer F` of normalized order one: this
  is the theorem `hilbertNormResidueSurjectivity` (module
  `Langlands.KTheory.HilbertNormResidueSurjectivityProof`), combined with
  `MilnorK2.hilbertNormResidue_symbol`.
- `fromK2 hζ hT D : TorusK2Cover.Extension hT D →* Cover hζ hT D` is the
  homomorphism from the cover of `T(F)` by `MilnorK2 F` to the `n`-fold cover,
  `TorusK2Cover.pushoutMap` for the Hilbert symbol:
  `(k, x) ↦ (MilnorK2.hilbertNormResidue hζ k, x)`.
  - `fromK2_inl`: on the kernels it is `MilnorK2.hilbertNormResidue hζ`;
  - `rightHom_fromK2`: it lies over the identity of `T(F)`;
  - `fromK2_sectionMap`: it carries `TorusK2Cover.sectionMap` to `sectionMap`;
  - `fromK2_surjective`: it is surjective, by `hilbertNormResidue_surjective`;
  - `ker_fromK2`: its kernel is the image in the cover by `MilnorK2 F` of the
    kernel of `MilnorK2.hilbertNormResidue hζ`.
- `pushoutEquiv hζ hT D` is the isomorphism of the push-out
  `TorusK2Cover.Pushout hT D (hilbertNormResidueSteinbergSymbol hζ)` of the
  cover by K₂ along the Hilbert symbol with `Cover hζ hT D`
  (`TorusK2Cover.pushoutEquiv`). `pushoutEquiv_inl`, `pushoutEquiv_fromOld` and
  `rightHom_pushoutEquiv` say that it is the identity on `μₙ(F)`, that it
  carries the image of the cover by K₂ to its image under `fromK2`, and that it
  commutes with the projections to `T(F)`.

The extension of `T(F)` by K₂(F), its push-out along the Hilbert symbol and
`Cover` are three different groups; the module relates them by `fromK2` and
`pushoutEquiv`.

## What is not contained

- No topology is put on the cover, and it is not shown to be a locally
  compact or totally disconnected group.
- The centre of the cover and its maximal abelian subgroups are not treated
  in this module. The modules
  `Langlands.Covering.BrylinskiDeligne.TorusCoverCentre` and
  `Langlands.Covering.BrylinskiDeligne.TorusCoverMaximalAbelian` treat them for
  `TorusSymbol.Extension hT D h` with an arbitrary bimultiplicative pairing
  `h`, of which `Cover hζ hT D` is the case `h = hilbertPairing hζ`.
- Archimedean fields are not covered.
- Only tori are treated, not the covers of general reductive groups.

## Normalization

Gan and Gao take `n` dividing the number `#μ(F)` of roots of unity of `F` and
define their `n`-th Hilbert symbol as a power of the Hilbert symbol of order
`#μ(F)`: `(−, −)ₙ = (−, −)_F^{#μ(F)/n}`. Here `(−, −)ₙ` is instead the
norm-residue symbol of degree `n` itself, `hilbertNormResidue hζ`, defined
directly from the Kummer character of `Xⁿ − b` and arithmetic local
reciprocity. The existence of a primitive `n`-th root of unity in `F` gives
`n ∣ #μ(F)`, but the module does not compare `hilbertNormResidue hζ` with a
power of the symbol of order `#μ(F)`, and makes no use of that symbol.

## Sources

W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), source
`gan-gao-2018-langlands-weissman-program`:

- §3.1, printed p. 204: the BD covering group is obtained from the extension
  of `G(F)` by K₂(F) by pushing it out along the `n`-th Hilbert symbol
  `K₂(F) → μₙ(F)`;
- §3.3, printed p. 205: the covering torus `T ×_D μₙ(F)` is generated by
  `μₙ(F)` and the elements `y(a)`, subject to the relations that `μₙ(F)` is
  central, `[y₁(a), y₂(b)] = (a, b)ₙ^{B_Q(y₁, y₂)}`,
  `y₁(a) · y₂(a) = (y₁ + y₂)(a) · (a, a)ₙ^{D(y₁, y₂)}` and
  `y(a) · y(b) = y(ab) · (a, b)ₙ^{Q(y)}`; it need not be abelian.

The module proves these relations for the explicit extension `Cover`; it
does not prove that they present the group.

J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by K₂*,
Publ. Math. IHÉS 94 (2001), source `brylinski-deligne-2001-central-extensions`:
10.1 and Construction 10.3, printed pp. 69–70, push the extension of `G(F)` by
K₂(F) out along `K₂(F) → K₂^cont(F)`, which for a nonarchimedean local field
is the Hilbert symbol with values in `μ(F)` (Moore's theorem). Gan and Gao
push out further, along their `n`-th symbol, to `μₙ(F)`; this module pushes out
along the symbol of degree `n` directly (see Normalization).
