# Reduction of the vanishing cycles at the origin of `𝓕ψ(j_!F[1])`

Module `Langlands.Correspondence.Laumon.FourierOriginCyclesReductionProof`, namespace
`Langlands.Henniart.Laumon`.

The module proves `fourierZeroExtendedShiftOriginCyclesReduction :
FourierZeroExtendedShiftOriginCyclesReduction.{u}` (statement in module
`FourierOriginCyclesInputs`). Two inputs imply `FourierZeroExtendedShiftOriginCyclesStatement`
(module `LocalFourierExchangedDoubleTransformReduction`):

- `FourierOriginVanishingCyclesStatement`: Laumon (1987), (2.3.2) and Proposition (2.3.2.1) (iii),
  printed pp. 159–160, at the origin of the dual line, natural in the input;
- `LocalFourierInfinityZeroNaturalStalkStatement` (module `LocalFourierFiniteTargetPhaseInputs`):
  Lemme (2.4.2.1) (ii), printed p. 162, at the stalk `R⁻¹Φ(B_K[1])_{(∞, s̄)}`, natural in the input.

This is the computation in Laumon's (2.5.6), printed p. 169, of the vanishing cycles at the origin
of `𝓕ψ(j_!F[1])` as `F^(∞,0')(F|η_∞)`. The module adds one ingredient that the inputs do not
contain. That ingredient is the natural representative `(j_!F[1])|η_∞ ≅ (F|η_∞)[1]`, which
follows from restriction.

## The representative at infinity

Let `F` be a lisse sheaf on `𝔾_m = gmOpen k`. Let `j` be the open immersion of `𝔾_m` into the line
`fourierLine k`, and let `e` be an end with punctured trait `η_e`. The map
`puncturedEndToLine k e : η_e ⟶ A` factors as `puncturedEndToGm k e` followed by `j`
(`puncturedEndToGm_comp_ι`). The isomorphisms below are natural isomorphisms of functors on
`LisseSheaf ℓ (gmOpen k)`. All complexes are taken in the derived category of condensed
`Λ`-modules, `Λ = Profinite.padicAlgClRingObj ℓ`, after forgetting bounded constructibility.

- `gmLisseComplexEndPullbackIso k ℓ e`: `L(puncturedEndToGm k e)^*` of `F` placed in degree `0` is
  `F|η_e` placed in degree `0`. Derived pullback agrees with the underived pullback on objects in
  degree `0` (`leftDerivedUpperStarIsoMapDerivedCategory` and `mapDerivedCategorySingleFunctor`),
  and pullback commutes with the passage from adic sheaves to condensed modules
  (`adicUpperStarCompCondensedModIso`). It is the end analogue of
  `gmLisseComplexOriginPullbackIso` (module `LocalFourierZeroInfinityGlobalReduction`).
- `gmZeroExtensionRestrictionIso k ℓ`: `L j^*(j_!F) ≅ F` on the underlying complexes. It combines
  the compatibility of bounded constructible and underlying pullback
  (`boundedConstructibleUpperStarCompatibility`) with the unit isomorphism
  `gmZeroExtensionUnitIso` (module `InversionTargetEndRestriction`).
- `gmZeroExtendedEndIso k ℓ e`: `(j_!F)|η_e ≅ F|η_e` in degree `0`. It composes
  `leftDerivedUpperStarCompOfEq` for the factorization above with the two isomorphisms above.
- `gmZeroExtendedShiftEndIso k ℓ e`: `(j_!F[1])|η_e ≅ (F|η_e)[1]`. It is the previous isomorphism
  after the commutation of the restriction functor with the shift by `1`.

At `e = .dualInfinity`, the component of `gmZeroExtendedShiftEndIso` at `F` is a
`LocalFourierRepresentative ℓ (j_!F[1]) (F|η_∞) .infinityZero`
(`gmZeroExtendedShiftInfinityRepresentative`). That type is stated with
`puncturedEndToLine k .infinity`, and the two ends `.infinity` and `.dualInfinity` give the same
map to the line by definition. The naturality square of `gmZeroExtendedShiftEndIso` is
`gmZeroExtendedShiftInfinityRepresentative_naturality`: for `g : F ⟶ F'`,
`L(q)^*(j_!g[1]) ≫ e_{F'} = e_F ≫ (g|η_∞)[1]`. This is the compatibility condition in the
naturality clause of `LocalFourierInfinityZeroNaturalStalkStatement`. No perversity input is
needed for this representative.

## The lift lemma

`isLocalFourierLisseLift_of_finiteFourierOriginStalk` takes the second input `hB`, a system `S`
on `finiteFourierOriginChart k` with `S.IsSystem`, and a local system `T`. It also takes functors
`K` to complexes on the line, `I` to lisse sheaves on `η_∞` and `V` to lisse sheaves on `η₀`, with
the following data:

- representatives `R X : K X|η_∞ ≅ (I X)[1]`, natural in the sense of the naturality clause above;
- identifications `θ X` of the monodromy of `V X` with `R⁻¹Φ(B_{K X}[1])_{(∞, s̄)}`, equivariant
  for `finiteFourierOriginStalkAction ℓ ψ S` and natural for `finiteFourierOriginStalkMap ℓ ψ S`.

Under these hypotheses `V` lifts `F^(∞,0')` on the inputs `I` for the system `T`
(`IsLocalFourierLisseLift ℓ ψ .infinityZero T I V`).

Proof. `hB` applied to `S` and `T` gives isomorphisms `d K V e` from
`R⁻¹Φ(B_K[1])_{(∞, s̄)}` to `F^(∞,0')(V)` together with their action and naturality clauses. The
stalk identification of the lift at `X` is `θ X` followed by `d (K X) (I X) (R X)`, read as a linear
equivalence of `ℚ̄_ℓ`-modules through `localFourierStalkScalars ℓ`.

- Equivariance: `IsLocalFourierStalkIdentification.trans_iso` (module
  `LocalFourierGlobalMonodromyInputs`) composes the equivariance of `θ X` with the action clause
  of `d`.
- Naturality: for `g : X ⟶ Y`, the naturality of `θ` carries the stalk map of `V g` to
  `finiteFourierOriginStalkMap ℓ ψ S (K g)`. The naturality clause of `d`, applied to `K g`, `I g`
  and the square `hR g`, carries that map to `localFourierStalkMap ℓ ψ .infinityZero T` of
  `I g`. The proof composes the two equalities.

## The reduction

`fourierZeroExtendedShiftOriginCyclesReduction`. Let `k`, `ℓ`, `ψ ≠ 1` and a local system `T` be
given. The first input gives a system `S` with `S.IsSystem`. It is applied to the functor
`F ↦ j_!F[1]` on `LisseSheaf ℓ (gmOpen k)`, whose values are perverse by
`isCurvePerverse_zeroExtendedShift` (module `FourierZeroExtensionReductionProof`) and
`zeroExtensionPerverse` (module `ZeroExtensionPerverseProof`). It returns `V`, `q`, `θ`, the
triangles, the equivariance of `θ` and its naturality. The lift lemma, applied with `I = F ↦ F|η_∞`
(`gmEndRestriction k ℓ .dualInfinity`) and the representatives
`gmZeroExtendedShiftInfinityRepresentative`, shows that `V` lifts `F^(∞,0')` on the inputs
`F|η_∞` for `T`. The functor `F ↦ 𝓕ψ(j_!F[1])` of the target is
`gmFourierZeroExtendedShift k ℓ ψ`, which agrees by definition with the composite to which the
first input was applied. So the map `q` and the triangles of the first input are those that the
target requires, and `Y = V` satisfies the target.

## References

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), 131–210: (2.3.2) and Proposition (2.3.2.1), printed
  pp. 159–160; Lemme (2.4.2.1), printed p. 162; (2.5.6), printed p. 169.

The finite-type, quasi-compactness and separation properties of the open multiplicative group use `OpenOverProperties`.
