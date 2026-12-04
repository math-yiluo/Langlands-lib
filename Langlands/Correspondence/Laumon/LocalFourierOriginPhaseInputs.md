# The inputs of the finite-origin phase of the local Fourier transform

The module `Langlands.Correspondence.Laumon.LocalFourierOriginPhaseInputs` states two
propositions that, together with two statements already in the Library, imply
`Langlands.Henniart.Laumon.LocalFourierOriginPhaseFromVanishingCyclesStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierComparison`). It also states this implication. It
states three propositions and proves nothing.

The notation is that of `LocalFourierComparison` and `TraitSpecialization` and their Markdown
pages. `k` is a finite field, `ℓ ≠ char k` a prime, `Λ = Profinite.padicAlgClRingObj ℓ`, `ψ` an
additive character of `k` with values in `ℚ̄_ℓ = PadicAlgCl ℓ`, and `K` a bounded constructible
complex on the source affine line `A` with coefficients `Λ`. `T` is the henselian trait of `A` at
the origin, with generic point `η`, generic immersion `j`, rational closed point `i` and
structure map `b : T → Spec k`. `K_T = localFourierOriginRestriction ℓ K` is the restriction of
`K` to `T`; for the phase `(0,∞')` it is the source restriction `R(K)`
(`localFourierSourceRestriction`). For `K_T` the module `TraitSpecialization` forms the
specialization triangle `Lb^* Li^* K_T → K_T → Dj_! C →`, whose generic cone
`C = traitSpecializationGenericCone Λ K_T h` is the restriction to `η` of the cone of the
specialization map. Here `h` is a proof that `traitSectionsRestriction Λ K_T` is invertible.

## Statements

| Declaration | Content | Source |
| --- | --- | --- |
| `CurvePerverseOriginGenericConeStatement` | for every finite field `k` in universe `u`, prime `ℓ ≠ char k`, bounded constructible `K` on `A` whose Weil realization is curve-perverse (`WeilComplex.IsCurvePerverse`) and proof `h` as above, there are a lisse sheaf `V` on `η` (`ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)`) and an isomorphism `C ≅ (localFourierInput ℓ V)[1]` | Laumon 1987, (2.2.1) and the proof of Lemme (2.2.1.1), printed p. 155; Beilinson–Bernstein–Deligne 1982, (4.0.1)–(4.0.2), printed p. 102; Fu 2014, proof of Lemma 4.1, printed pp. 112–113 |
| `LocalFourierChartFunctorialComparisonStatement` | for every `k`, `ℓ`, `ψ` and phase `φ` there are a system `S` on the global chart with `S.IsSystem`, a `LocalFourierSystem` `T` and a kernel identification `bc` such that for every `K` some exchange `t` satisfies `IsLocalFourierChartExchange`, and for every complex `Y` on `T` some `θ` satisfies `IsChartVanishingShift` for the strict local kernel of `Y` and the shift `2`, with `IsLocalFourierChartEquivariant` for `localFourierChartComparison ℓ ψ φ T bc K d t θ` and every morphism `d : R(K)[−1] ⟶ Y` | Laumon 1987, Lemme (2.4.2.1), printed p. 162; SGA 7 XIII (2.1.1)–(2.1.2), printed pp. 98–100 |
| `LocalFourierOriginPhaseReductionStatement` | `TraitSpecializationTriangleStatement`, `InfiniteFourierLisseVanishingStatement` and the two propositions above imply `LocalFourierOriginPhaseFromVanishingCyclesStatement`, all in the same universe `u` | Fu 2014, Lemma 4.1 and its proof, printed pp. 112–113; Laumon 1987, Proposition (2.3.3.1) and its proof, printed p. 161 |

The sources are G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), 131–210; L. Fu, *A Thom–Sebastiani theorem in
characteristic p*, Math. Res. Lett. 21 (2014), no. 1, 101–119; A. Beilinson, J. Bernstein and
P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982); and P. Deligne, *Le formalisme des cycles
évanescents*, SGA 7 II, Exposé XIII, Lecture Notes in Mathematics 340 (1973), 82–115. Page
numbers are those printed on the pages.

## Notes on the statements

**The generic cone of a perverse complex.** Laumon (2.2.1) records that for a perverse sheaf `K`
on a smooth curve the restriction of `K` to the geometric generic point of the henselian trait at
a closed point `x` is concentrated in degree `−1`. In the proof of Lemme (2.2.1.1) he adds, from
Beilinson–Bernstein–Deligne (4.0), that `H^0(K)` has punctual support, that `H^{−1}(K)` has no
sections with punctual support, and that the other cohomology sheaves vanish. These are the
conditions (4.0.1) and (4.0.2) of Beilinson–Bernstein–Deligne at the closed point and at the
generic point. So the closed fibre of `K_T` has cohomology in degrees `−1` and `0`, its generic
fibre only in degree `−1`, and the specialization map is injective on `H^{−1}`. The long exact
sequence of the cone then shows that the cone of the specialization map is concentrated in degree
`−1`. Its restriction `C` to `η` is therefore `V[1]` with `V = H^{−1}(C)`, a constructible sheaf
on the spectrum of a field, hence lisse. Fu's proof of Lemma 4.1 uses the corresponding triangle
`K' → K → j_! RΦ_η(K) →`, with `RΦ_η(K)` the cone of `K_s̄ → K_η̄`. The statement takes the
perversity hypothesis on the Weil realization of `K`, as `LocalFourierOriginPhaseFromVanishingCyclesStatement`
does, and quantifies over the proof `h` that the generic cone needs; the conclusion is the
existence of the data `V` and `c` of `IsLocalFourierOriginPhase`.

**The chart comparison for arbitrary morphisms.** `LocalFourierChartComparisonStatement` asserts
the equivariance of `localFourierChartComparison` only for the identification
`e.shiftedSourceIso` of `R(K)[−1]` with `Dj_! V` induced by a representative `e`. The
finite-origin phase needs it for the specialization quotient `q : K_T[−1] ⟶ Dj_! V`, which is not
invertible when `K` has a nonzero stalk at the origin. `LocalFourierChartFunctorialComparisonStatement`
keeps the data `S`, `T`, `bc` and `t` of `LocalFourierChartComparisonStatement` and allows every complex `Y` on
`T` and every morphism `d : R(K)[−1] ⟶ Y`. The comparison is `t.hom₃`, followed by the map of the
local system `T` on the kernel morphism `localFourierStrictKernelIso` induced by `bc` and `d`,
followed by `θ`. For each `K` an exchange `t` is chosen. With `K` and `t` fixed, a shift
comparison `θ` is chosen for each `Y`, before the quantification over `d`. For `Y = Dj_! V` the strict local kernel of `Y` is
`localFourierLocalStrictKernel ℓ ψ φ V`, by `localFourierKernel_eq`, and the case
`d = e.shiftedSourceIso.hom` of the equivariance clause is the equivariance clause of
`LocalFourierChartComparisonStatement`. The statement omits the weak étaleness of the map of
charts and the invertibility of the comparison, which the reduction does not use. Laumon states
(2.4.2.1) for an isomorphism `π^*K ≅ V_![1]` and calls it immediate; the comparison he uses is
functorial in the source complex because the vanishing cycles are derived functors
(SGA 7 XIII (2.1.1)–(2.1.2)) and the kernel construction is a functor of the source complex.

**The reduction.** `LocalFourierOriginPhaseReductionStatement` takes four hypotheses, in this
order: `TraitSpecializationTriangleStatement` (module `TraitSpecialization`),
`InfiniteFourierLisseVanishingStatement` (module `InfiniteChartAcyclicityInputs`),
`CurvePerverseOriginGenericConeStatement` and `LocalFourierChartFunctorialComparisonStatement`. It
uses `InfiniteFourierLisseVanishingStatement`, a part of
`InfiniteFourierChartAcyclicityStatement` (module `KernelAcyclicity`), rather than the whole
acyclicity statement. The argument it formalizes is Fu's proof of Lemma 4.1 applied to Laumon's
(2.3.3.1):

1. `TraitSpecializationTriangleStatement` gives the identity-chart system `U`, the two
   invertibilities `h` and `h₀` and `IsTraitSpecializationTriangle` for `K_T`, which is bounded
   constructible as a pullback of `K`. `CurvePerverseOriginGenericConeStatement` gives `V` and
   `c : C ≅ V[1]`, and so the quotient map `q` of `IsLocalFourierOriginPhase`.
2. `LocalFourierChartFunctorialComparisonStatement` for the phase `(0,∞')` gives `S`, `T`, `bc`,
   the exchange `t`, the shift comparison `θ` for `Y = Dj_! V`, and the equivariance of the
   comparison built from `q`. Taking stalks at the closed pair and the two degree shifts gives
   the equivariance of the map `d` of `IsLocalFourierOriginPhase`.
3. The first term `Lb^* Li^* K_T` of the specialization triangle is the restriction to `T` of the
   pullback `K''` to `A` of the restriction of `K` to the origin, a complex whose cohomology
   sheaves are lisse on all of `A`. The global kernel of `K''` at `∞'` has zero special
   restriction, because the kernel is extended by zero across `D × ∞'`
   (`isZero_infiniteFourierChartKernel_special`, module `InfiniteKernelSpecialRestriction`),
   and its vanishing cycles are zero on `A × s̄_∞'` by `InfiniteFourierLisseVanishingStatement`
   with `U = A`. Through the exchange for `K''` and the kernel identification, the special
   restriction and the vanishing cycles, hence also the nearby cycles, of the local kernel of
   `Lb^* Li^* K_T` are zero at the closed pair. The local kernel of the rotated specialization
   triangle then shows that `q` induces isomorphisms of the stalks at the closed pair of the
   special restrictions and of the nearby cycles. The morphism of vanishing-cycles triangles
   given by the system `T` therefore induces an isomorphism of the stalks of the vanishing
   cycles. Since `t.hom₃` and `θ` are invertible, `d` is invertible.

This keeps the closed-fibre term in the identity specialization, so it applies when `K` has a
nonzero stalk at the origin, the case needed in the inversion argument of Laumon (2.5.6),
printed p. 169.

## Instance settings

All three declarations are `Prop`-valued definitions in universe `u`, in the namespace
`Langlands.Henniart.Laumon`. Like `LocalFourierComparison`, the module switches off the
weil-conjectures instances `CategoryTheory.sfbRegularAbMonoidal`,
`CategoryTheory.sfbRegularAbSymmetric` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, and uses
`HasDerivedCategory.ofIsGrothendieckAbelian` as a local instance with priority `20000`. The
derived categories and the functors in the statements are therefore those of
`LocalFourierComparison`. Each declaration reports exactly the axioms `propext`,
`Classical.choice` and `Quot.sound`.
