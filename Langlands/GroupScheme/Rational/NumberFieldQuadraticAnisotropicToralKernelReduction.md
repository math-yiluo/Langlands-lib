# Reduction of the anisotropic quadratic toral kernel to rank-one subgroups

Module: `Langlands.GroupScheme.Rational.NumberFieldQuadraticAnisotropicToralKernelReduction`.
All declarations are in the namespace
`Langlands.GroupScheme.QuadraticAnisotropicToralKernel`.

The main theorem,
`numberFieldQuadraticAnisotropicToralKernel_of_rankOneSubgroup`, proves

`QuadraticAnisotropicCorootRankOneSubgroupStatement.{u} →
  NumberFieldQuadraticAnisotropicToralKernelStatement.{u}`.

So the toral kernel statement for number fields (cocycles of an anisotropic maximal
torus split by a quadratic extension `L/F` that are trivial at the real places become
trivial in the simply connected group `G`) is reduced to the algebraic existence of
rank-one subgroups of inner type `A_1` through coroot components of the torus. The
arithmetic inputs are theorems of the Library:
`numberFieldInnerTypeASimplyConnectedGaloisHasseKernel_of_reducedNormLocality` with
`Langlands.CentralSimple.numberFieldReducedNormLocality` (the Hasse principle for
simply connected groups of inner type `A`), and
`simplyConnectedRealToAllPlacesComparison` (triviality at the complex and finite
places).

## Notation

`F` is a number field, `L/F` Galois of degree `2` with nontrivial automorphism `σ`,
`b = algebraBaseMap F L`, `T` a commutative group scheme over `F` with
`i : T → G` a maximal torus, `T_L` split and `T` anisotropic. A cocycle is a
`Cocycle T.toGrp (GaloisCocycle.cover F L)`; `RealTrivial θ` is the hypothesis of
the target statement on the real places, stated as a definition in this module.

## The steps

**Descent of `χ ≫ ν`** (`exists_descent_character_comp_cocharacter`, imported from
`Langlands.GroupScheme.Rational.QuadraticAnisotropicTorusLattices`). That module proves
that the quadratic involution negates characters and cocharacters of `T_L`
(`character_galois_eq_neg`, `cocharacter_galois_eq_neg`). The two signs cancel in
`χ ≫ ν`, which is therefore the base change of an endomorphism `π` of `T`.

**The identity through simple coroots** (`exists_sum_character_comp_simpleCoroot`).
For a split torus with a root datum `P` and a base `B` whose coroots span the
cocharacter lattice, the simple coroots form a basis (`Module.Basis.mk` from
`B.linearIndepOn_coroot` and `B.span_coroot_support`); with the dual characters `χ_s`
(perfect pairing), `∑_s χ_s ≫ α_s^∨ = 𝟙`. This is checked on characters
(`IsSplitTorus.hom_ext_of_characters`): `α_s^∨ ≫ ψ = ⟨ψ, α_s^∨⟩ • 𝟙` by
`eq_gmEndEquiv_zsmul`, and `∑_s ⟨ψ, α_s^∨⟩ χ_s = ψ` by pairing with the basis
expansion of a cocharacter.

**Cocycle facts** (`Cocycle.IsTrivial.of_toFun_eq`, `isTrivial_of_cohomologous`,
`Cocycle.IsTrivial.cohomologous`, `map_add_toFun`). Triviality depends only on the values;
a cocycle cohomologous to a trivial one is trivial; two trivial cocycles are
cohomologous; and for a commutative group scheme `T`, mapping a cocycle along a sum
`f + g` of homomorphisms multiplies the values.

**Local triviality** (`RealTrivial.map`, `locallyTrivial_of_realTrivial`). Real-place
triviality is preserved by homomorphisms. For a simply connected group `D`, a cocycle
on `GaloisCocycle.cover F L` trivial at the real places is trivial at every place:
`simplyConnectedRealToAllPlacesComparison` compares it with the unit coboundary.

**The rank-one case** (`rankOne_isTrivial`). If `π_L = χ ≫ P.coroot j` for a root
datum `P` of `i_L`, the hypothesis `QuadraticAnisotropicCorootRankOneSubgroupStatement`
gives a closed subgroup `d : D → G` and `t : T → D` with `t ≫ d = π ≫ i`, where `D`
is simply connected, absolutely almost simple and has a Tits index of inner type
`A_1`. The cocycle `θ.map t` of `D` is real-trivial, hence locally trivial, hence
trivial by the inner type `A` Hasse theorem; so its image `(θ.map π).map i` in `G` is
trivial.

**The torus in an inner twist** (`torusChart`, `torusChart_isIndependent`,
`torusInclusion`, `chart_torusInclusion`, `difference_map_toFun`,
`torusInclusion_baseChange`). Let `ζ` be a cocycle of `T` and `D` an inner twist
(`Cocycle.InnerTwist`) of `G` by `ζ.map i`. Reading `i` through the charts of `D`
gives a local family of homomorphisms `T → D.obj`; the charts at two points differ by
conjugation by a value of `ζ.map i`, which commutes with the image of the commutative
`T`, so the family is independent of the point and descends
(`LocalGroupHom.descend`) to `i' : T → D.obj`, equal to `i` in every chart. If
`ζ' = ζ₁ · ζ` pointwise, the difference of `ζ'.map i` in `D` is `ζ₁.map i'`. Over the
cover, `i'` followed by the recovered isomorphism `D.chart.toBaseChangeIso` is the base
change of `i`.

**Componentwise induction** (`sum_isTrivial`). Fix `P` and endomorphisms `π_k` of `T`
whose base changes are `χ_k ≫ P.coroot j_k`. By induction on a finite set `s`, for
every simply connected `G`, maximal torus `i : T → G` with `P` a root datum of `i_L`,
and real-trivial `θ`, the image `(θ.map (∑_{k ∈ s} π_k)).map i` is trivial. For
`s = ∅` the cocycle is the unit. For `insert a s`, let `c` be the image of
`ζ = θ.map (∑_s π_k)`, trivial by induction, and let `D` be the inner twist of `G` by
`c` (`Cocycle.innerTwist`). Then `D.obj` is simply connected
(`isSimplyConnected_fieldExtension_iff` and `isSimplyConnected_iff_of_iso` with
`D.chart.toBaseChangeIso`); `i'` is a maximal torus (`maximalTorusBaseChange` for
`i`, `IsMaximalTorus.comp_iso`, `IsClosedSubgroup.of_baseChange_of_isAffine` and
`IsMaximalTorus.of_baseChange`); and `P` is a root datum of `i'_L`
(`IsRootDatumOf.comp_iso`). The rank-one case in `D.obj` makes `(θ.map π_a).map i'`
trivial, which is the difference of `(θ.map (π_a + ∑_s π_k)).map i` in `D`; by
`Cocycle.InnerTwist.cohomologous_iff_difference_isTrivial` this cocycle is
cohomologous to the trivial `c`, hence trivial.

**The reduction** (`numberFieldQuadraticAnisotropicToralKernel_of_rankOneSubgroup`).
`G_L` is simply connected and `i_L` is a split maximal torus, so
`rootDatumExistenceIndependent` gives a reduced root datum `P` of `i_L`, its coroots
span `X_*(T_L)` by `splitSimplyConnectedCorootSpan`, and
`SplitExistence.nonempty_base_int` gives a base `B`. The decomposition of the
identity and the descent step give endomorphisms `π_s` of `T` with
`(π_s)_L = χ_s ≫ α_s^∨`; their sum is `𝟙_T` because base change is faithful
(`baseChange_map_injective`) and additive. Then `sum_isTrivial` over all of `B`
gives the triviality of `(θ.map 𝟙).map i = θ.map i`.

## Provenance

The argument follows the componentwise induction of V. Platonov and
A. Rapinchuk, *Algebraic Groups and Number Theory* (1994), proof of
Proposition 6.25 (printed pp. 394–395), adapted from the cyclic quintic case there
to a quadratic extension, and the coroot basis of a simply connected group used in
the proof of Lemma 6.18 (printed p. 330). Where the book conjugates the torus by an
element `g` with `ξ_n = g⁻¹ τ(g)`, the Lean proof uses the equivalent inner twist by
the partial product, which keeps the same torus. In the PDF of the book that was
consulted, the page number is the printed page plus 10.
