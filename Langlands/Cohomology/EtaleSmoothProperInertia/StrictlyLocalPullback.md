# Étale cohomology pullback to the geometric generic fibre over a strictly henselian base

The module `Langlands.Cohomology.EtaleSmoothProperInertia.StrictlyLocalPullback`
proves smooth proper specialization for the Library's étale cohomology over a
strictly henselian local ring. Mathematically this is Milne, *Étale cohomology*
(1980), VI, Corollary 4.2 (printed p. 230), at a strictly henselian base: the
cohomology of the total space equals that of every geometric fibre. The
implemented proof transfers the theorem of the weil-conjectures package to the
Library's operators.

## Statement

`bijective_cohomologyPullback_app_of_smooth_of_isProper`. Let `A : Type u` be a
strictly henselian local ring and `π : Y ⟶ Spec A` smooth and proper. Let
`t : Spec Ω ⟶ Spec A` be a geometric point (`Ω` a separably closed field) and
`h : Y_t ⟶ Y` the base change of `t` along `π` (a pullback square `sq`). Let
`N ≠ 0` be an integer invertible in `A`, and `G` an étale sheaf of `R`-modules on
`Y` with `N • 𝟙 G = 0`, whose lift `sheafLift R Y` (module
`Langlands.Geometry.EtaleCoefficientUniverseLift`) has a finite locally constant
underlying sheaf of sets (`Scheme.IsSetFLC`). Then for every `q` the Library's
pullback

`(cohomologyPullback h R q).app G : H^q(Y_ét, G) ⟶ H^q((Y_t)_ét, h^* G)`

is bijective. Any `HasDerivedCategory` instances may be used on the three
categories involved.

## Proof

By `bijective_cohomologyPullback_app_of_bijective_mapExactFunctor` of
[PullbackExt](PullbackExt.md), it suffices that inverse image along `h` is
bijective on every `Ext^m(R_Y, G)`. `HasExt` instances come from the derived
categories (`hasExt_of_hasDerivedCategory`). By
`bijective_mapExactFunctor_inverseImage_iff_lift` of [LiftExt](LiftExt.md) this
is bijectivity of the pullback of weil-conjectures on `Ext^m(ULift R_Y, G↑)`.
The underlying abelian sheaf of `G↑` is killed by `N`, as the lift is additive.
So `bijective_mapExactFunctor_upperStar_of_smooth_of_isProper_of_torsion` of
[TorsionSpecializationExt](TorsionSpecializationExt.md) applies, with
`Λ = ULift R`.
