# The specialization input for the generic cone at the origin

The module `Langlands.Correspondence.Laumon.CurvePerverseOriginGenericConeInputs` states one
proposition, the injectivity on `𝓗⁻¹` of the specialization map of a perverse complex at the
origin, and the implication from it to
`Langlands.Henniart.Laumon.CurvePerverseOriginGenericConeStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierOriginPhaseInputs`). It states two propositions and
proves nothing.

The notation is that of `LocalFourierOriginPhaseInputs` and `TraitSpecialization` and their
Markdown pages. `k` is a finite field, `ℓ ≠ char k` a prime, `Λ = Profinite.padicAlgClRingObj ℓ`,
and `K` a bounded constructible complex on the affine line `A = (fourierLine k).left` with
coefficients `Λ`. `T = endTrait k .zero` is the henselian trait of `A` at the origin, with generic
point `η = puncturedEnd k .zero`, generic immersion `j = puncturedEndToTrait k .zero`, rational
closed point `i` and structure map `b : T → Spec k`. `K_T = localFourierOriginRestriction ℓ K` is
the derived pullback of `K` to `T`. For a proof `h` that `traitSectionsRestriction Λ K_T` is
invertible, `s = traitSpecializationMap Λ K_T h : Lb^* Li^* K_T ⟶ K_T` is the specialization map,
and `traitSpecializationGenericCone Λ K_T h = Lj^*(cone s)` is its generic cone.

## Statements

| Declaration | Content | Source |
| --- | --- | --- |
| `CurvePerverseOriginSpecializationMonoStatement` | for every finite field `k` in universe `u`, prime `ℓ ≠ char k`, bounded constructible `K` on `A` whose Weil realization is curve-perverse (`WeilComplex.IsCurvePerverse`) and proof `h` as above, the map `H^{−1}(Lj^* s)` (`DerivedCategory.homologyFunctor _ (-1)` applied to `L(j^*)` of `s`) is a monomorphism of module objects on `η` | Laumon 1987, (2.2.1) and the proof of Lemme (2.2.1.1), printed p. 155; Beilinson–Bernstein–Deligne 1982, (4.0.1)–(4.0.2), printed p. 102 |
| `CurvePerverseOriginGenericConeReductionStatement` | `CurvePerverseOriginSpecializationMonoStatement` implies `CurvePerverseOriginGenericConeStatement`, both in the same universe `u` | the same places |

The sources are G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), 131–210, and A. Beilinson, J. Bernstein and
P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982). Page numbers are those printed on the
pages.

## Notes on the statements

**The injectivity of specialization.** In the proof of Lemme (2.2.1.1) Laumon recalls from
Beilinson–Bernstein–Deligne (4.0) that for a perverse sheaf `K` on a smooth curve, `𝓗⁰(K)` has
punctual support, `𝓗⁻¹(K)` has no nonzero sections with punctual support, and the other
cohomology sheaves vanish. At a closed point `x`, the absence of sections supported at `x` is the
condition (4.0.2) of Beilinson–Bernstein–Deligne in degree `−1`. For a sheaf `F` on a henselian
trait the kernel of the specialization map `F_s̄ → F_η̄` consists of the sections over the strict
henselization supported on the closed point, so the specialization map of `𝓗⁻¹(K)` at `x` is
injective.

The proposition `CurvePerverseOriginSpecializationMonoStatement` is the arithmetic form of this
injectivity at the origin. The restriction `Lj^* s` of the specialization map to `η` goes from
the pullback `L(b ∘ j)^* Li^* K_T` of the closed fibre of `K_T` to the generic fibre `Lj^* K_T`.
Its cohomology map in degree `−1` goes from the pullback to `η` of the closed stalk of `𝓗⁻¹(K)`
to the restriction of `𝓗⁻¹(K)` to `η`, both as module objects on the pro-étale site of `η`.
Since `η` is the spectrum of a field, this map is a monomorphism when its geometric stalk, the
specialization map `𝓗⁻¹(K)_s̄ → 𝓗⁻¹(K)_η̄`, is injective. The statement keeps the hypotheses of
`CurvePerverseOriginGenericConeStatement`: the perversity of the Weil realization of `K` and the
proof `h`, which the specialization map needs.

**The reduction.** `CurvePerverseOriginGenericConeReductionStatement` has
`CurvePerverseOriginSpecializationMonoStatement` as its only hypothesis and
`CurvePerverseOriginGenericConeStatement` as its conclusion. The argument is the one sketched in
`LocalFourierOriginPhaseInputs.md`. By the perversity of the Weil realization, the cohomology
sheaves `𝓗ⁿ(K)` vanish for `n ∉ {−1, 0}`, and `𝓗⁰(K)` vanishes on a nonempty open subset of `A`,
which contains the generic point of `A`, the image of `η`. So the closed fibre of `K_T` has
cohomology only in degrees `−1` and `0`, and its generic fibre `Lj^* K_T` only in degree `−1`.
The long exact cohomology sequence of the distinguished triangle `Lj^*` of the cone triangle of
`s`, together with the injectivity on `H^{−1}`, shows that the generic cone `C` has cohomology
only in degree `−1`. Hence `C ≅ H^{−1}(C)[1]`, and `H^{−1}(C)` is a constructible sheaf on the
spectrum of a field, hence lisse; it is the lisse sheaf `V` with `C ≅ (localFourierInput ℓ V)[1]`.

## Instance settings

Both declarations are `Prop`-valued definitions in universe `u`, in the namespace
`Langlands.Henniart.Laumon`. Like `LocalFourierOriginPhaseInputs`, the module switches off the
weil-conjectures instances `CategoryTheory.sfbRegularAbMonoidal`,
`CategoryTheory.sfbRegularAbSymmetric` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, and uses
`HasDerivedCategory.ofIsGrothendieckAbelian` as a local instance with priority `20000`. The
derived categories and the functors in the statements are therefore those of
`LocalFourierOriginPhaseInputs`.
