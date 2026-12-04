# Field monodromy of the Kummer line on the punctured end trait

The Kummer inputs in Laumon (1987), (2.5.3.1), printed p. 165, are
pullbacks along a uniformizer of the Kummer sheaves of Remarque
(1.1.3.7), printed p. 140, which are defined through continuous
characters of the projective limit of the groups of roots of unity.
This file treats the characters of finite order that factor through a
single level `n` of that limit, given by a character `χ` of `ZMod n`
over finite constants containing a primitive `n`-th root of unity
`ζ₀`. It computes their arithmetic monodromy on the punctured end
trait: the stalk is a line, and a Galois element that multiplies a
chosen `n`-th root `ϖ` of the uniformizer by `ζ₀ ^ a` acts on it by
`χ (-a)`.

## Statements

- `fieldMonodromy_kummer_of_root`: let `K` be a field with separable
  closure `Ω`, let `h' : Spec K ⟶ 𝔾_m` (the punctured line
  `fourierPuncturedLine k` over the finite field `k`) induce
  `c : k →+* K` on constants and send the coordinate to `t`, and let
  `V` be a lisse sheaf on `Spec K` whose condensed model is isomorphic
  to `h'^*` of the `χ`-summand of the Kummer cover `uⁿ = x`
  (`condensedProjector` for `kummerCoverOver` and the translations by
  powers of `ζ₀`). If `ϖ ^ n = t` in `Ω`, the stalk of `V` at the
  geometric point has `Module.finrank` one over `PadicAlgCl ℓ`, and an
  element `σ` of `Gal(Ω/K)` with `σ ϖ = c (ζ₀ ^ a.val) · ϖ` acts on it
  by `χ (-a)`.
- `fieldMonodromy_endKummerSheaf_of_root`: the case of
  `endKummerSheaf k ℓ n hζ₀ e χ` on the punctured end at `e`, with
  `K = endField k`, `Ω = endGenericClosure k`, the map
  `endUniformizerToGm k e` and `t` the uniformizer
  `endUniformizer k e`.

The sign `χ (-a)` comes from the convention that Galois elements act on
stalks through pullback of sections.

## Proof

For `fieldMonodromy_kummer_of_root`, the image of `ϖ` in the algebraic
closure is an `n`-th root of the coordinate at the geometric point
`fieldGeometricPoint K Ω ≫ h'` (computed with
`fieldGeometricPoint_appTop_ΓSpecIso_inv`). It defines a lift `w` of the
point to the Kummer cover (`Scheme.kummerCoverLift`). The Kummer cover
is finite étale, the exponent `n` is invertible, and it splits over the
point because the image of `ζ₀` there is a primitive `n`-th root of
unity (`kummerConstantRoot_isPrimitiveRoot`, `kummerCover_split`).
Hence the cover adjoint of the character summand is invertible
(`isIso_character_coverAdjoint_over`), and
`fieldMonodromy_characterCover` applies with the translations
`kummerCoverTranslation`. It gives rank one and the scalar `χ (-a)` for
every `σ` that moves `w` by the translation of `a`.

It remains to show `σ ≫ w = w ≫ (translation by a)` when
`σ ϖ = c (ζ₀ ^ a.val) · ϖ`. Two maps into the Kummer cover agree when
they agree after projection and on the tautological root section
(`Scheme.kummerCover_hom_ext`). The projections agree because `σ`
fixes the base point (`fieldGaloisSpecIso_over`). On the root section,
`w` gives `ϖ` (`Scheme.kummerCoverLift_appTop_root`), the translation
multiplies the root by `ζ₀ ^ a.val` (`Scheme.kummerVadd_appTop_root`),
and `σ` acts on the image of `ϖ` through its lift to the algebraic
closure (`fieldGaloisLift_algebraMap`). The hypothesis on `σ ϖ` makes
the two sides equal.

For `fieldMonodromy_endKummerSheaf_of_root`, `endUniformizerToGm k e`
induces the constant map on `k` (`gmSpecHom_comp_gmStructure`) and sends
the coordinate to the uniformizer (`gmSpecHom_appTop_gmCoordinate`).
The condensed model of `endKummerSheaf` is the pullback of the Kummer
character summand: the pullback comparison
`adicUpperStarCompCondensedModIso` composed with the counit of the
equivalence of adic sheaves with condensed modules and
`kummerLine_eq_condensedKummerLine`.
