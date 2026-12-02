# The inputs of Laumon's Lemme (2.5.3.2)

The module `Langlands.Correspondence.Laumon.IsolatedNearbyCyclesSummandReductionStatement`,
namespace `Langlands.Henniart.Laumon`, splits `IsolatedNearbyCyclesSummandStatement` (module
`Langlands.Correspondence.Laumon.IsolatedNearbyCycles`) into the results that Laumon's proof
uses. One of them is already stated in the Library: the proper exchange of vanishing cycles with
`ℓ`-adic coefficients, `VanishingCyclesAdicProperExchangeStatement` (module
`Langlands.Correspondence.Laumon.VanishingCycles`, SGA 7 XIII (2.1.7.1)). This module states the
other two, and states that the three imply the lemma. It states propositions and proves nothing.

The lemma is Laumon (1987), Lemme (2.5.3.2), printed p. 167. `IsolatedNearbyCycles.md` describes
it, its three claims and the maps of strict charts in it. Laumon's proof reads: "On peut supposer `h` propre et alors
`RΨ_g(Rh_{η*}K) = Rh_{s*}RΨ_f(K)` ([SGA7] XIII (2.1.7.1)), d'où
`RΨ_g(Rh_{η*}K)_ȳ = RΓ(X_ȳ, RΨ_f(K))`. Or `RΨ_f(K)_x̄` est facteur direct de
`RΓ(X_ȳ, RΨ_f(K))` par hypothèse, d'où la conclusion." The equality after "alors" is the proper
exchange. The step "d'où" is proper base change for `h_s`. One new statement records the
last sentence together with that proper base change. The other is the finiteness theorem that
makes the last sentence apply: `RΨ_f(K)` is constructible.

## The statements

| Declaration | Content | Source |
| --- | --- | --- |
| `IsolatedSupportCounitSplitStatement` | over a separably closed field, the stalk at an isolated closed point `z` of the support of `G` in its fibre under a proper map `p` is split off the stalk of `Lp^* Rp_* G` by the counit | Laumon 1987, proof of Lemme (2.5.3.2), p. 167, with proper base change; derived, see below |
| `StrictNearbyCyclesBoundedConstructibleStatement` | nearby cycles on a strict chart of finite type over the strict trait preserve bounded constructible `ℚ̄_ℓ`-complexes | derived from SGA 4½, *Th. finitude*, Théorème 3.2, printed p. 244 (torsion coefficients), see below |
| `IsolatedNearbyCyclesSummandReductionStatement` | `VanishingCyclesAdicProperExchangeStatement` and the two statements above imply `IsolatedNearbyCyclesSummandStatement` | Laumon 1987, proof of Lemme (2.5.3.2), p. 167 |

All three are `Prop`-valued definitions in one universe `u`, the universe of the schemes, of the
fields and of the rings. The coefficients are `Λ = Profinite.padicAlgClRingObj ℓ`, the ring
object of `ℚ̄_ℓ`, and complexes live in the derived category of `condensedRingObj Λ`-modules on
the pro-étale site, as in `IsolatedNearbyCyclesSummandStatement`. Stalks at a geometric point
`w : Spec Ω ⟶ Z` are `L(w)^*⟦Λ⟧`, and `derivedUpperStarLowerStarAdjunction Λ p` is the adjunction
`Lp^* ⊣ Rp_*`.

## The splitting at an isolated point

`IsolatedSupportCounitSplitStatement` takes a prime `ℓ`, a separably closed field `κ` with
`ringChar κ ≠ ℓ`, and schemes `Z` and `Y` that are separated, quasi-compact and locally of
finite type over `Spec κ` (by `sZ` and `sY`), with a proper `p : Z ⟶ Y` over `Spec κ`. Let `G` be
a bounded constructible complex on `Z`, `F` a separably closed field and `z : Spec F ⟶ Z` a
geometric point whose image point `z̄` is closed in `Z`. Suppose that some open `U` of `Z`
contains `z̄` and that `Lw^* G` is zero for every geometric point `w : Spec Ω ⟶ Z` (`Ω` separably
closed) whose image point lies in `U`, has the image `p(z̄)` in `Y`, and differs from `z̄`. Then
`Lz^*` of the counit `Lp^* Rp_* G ⟶ G` is a split epimorphism.

The hypothesis says that `z̄` is isolated in the intersection of the support of `G` with the
fibre `p⁻¹(p(z̄))`, the support being read on geometric stalks. The conclusion is Laumon's "facteur
direct". By proper base change, with `ȳ = z ≫ p` and `Z_ȳ = Z ×_Y Spec F`, the source
`Lz^* Lp^* Rp_* G = Lȳ^* Rp_* G` is `RΓ(Z_ȳ, G)`, and the map is the restriction to the stalk of
`G` at the `F`-point `z'` of `Z_ȳ` given by `z`. For torsion coefficients prime to the residue
characteristics, proper base change is SGA 4, XII, Théorème 5.1(iii) and Corollaire 5.2(iii),
printed pp. 87–89. For bounded constructible complexes of `ℚ̄_ℓ`-modules on the pro-étale site,
as here, the weil-conjectures theorem
`AlgebraicGeometry.ProEtale.CondensedRing.isIso_baseChangeMap_app_padicAlgCl_of_isProper` states
that the base change map `Lg^* Rp_* ⟶ Rp'_* Lg'^*` of a Cartesian square with `p` proper, whose
lower corners are noetherian schemes over fields in which `ℓ` is invertible, is an isomorphism at
every bounded constructible complex; here it applies to `g = ȳ`.

The statement is true. The point `p(z̄)` is closed, since `p` is proper. The residue fields of the
closed points `z̄` and `p(z̄)` are finite over `κ` (Hilbert's Nullstellensatz), hence purely
inseparable over the separably closed field `κ`, so `κ(z̄)` is purely inseparable over `κ(p(z̄))`. So the
fibre of `Z_ȳ ⟶ Z` over `z̄` is the spectrum of the local ring `F ⊗_{κ(p(z̄))} κ(z̄)`: the point
`z'` is the only point of `Z_ȳ` over `z̄`, and it is closed. Every other point of the preimage
`U'` of `U` in `Z_ȳ` maps to a point of `U` over `p(z̄)` different from `z̄`, so by hypothesis the
pullback `G'` of `G` to `Z_ȳ` has zero geometric stalks on `V ∩ U'`, where `V = Z_ȳ ∖ {z'}`. As
`G'` is constructible, it vanishes on `V ∩ U'`. The Mayer–Vietoris triangle of the cover of
`Z_ȳ` by `U'` and `V` then splits `G'` as `i_* i^* G' ⊕ b_! b^* G'`, where `i` is the inclusion of
`z'` and `b` that of `V`, and the restriction `RΓ(Z_ȳ, G') ⟶ G'_{z'}` is the projection onto the
first summand.

The statement is not in Laumon's paper as a separate result: it records his last sentence and the
proper base change before it, for an arbitrary proper `p` over a separably closed field. It is
used for the special fibre `ḡ_s` of the proper half of a compactification, over the residue field
of the strict trait.

## Constructibility of nearby cycles

`StrictNearbyCyclesBoundedConstructibleStatement` takes a prime `ℓ` and a finite field `k` with
`ringChar k ≠ ℓ`, a ring map `ι : A →+* endStrictRing k` and `f : X ⟶ Spec A` whose strict chart
`strictChart ι f` is quasi-compact and locally of finite type over the strict trait
`Spec (endStrictRing k)`. For every bounded constructible complex `K` on the chart, the nearby
cycles `Ψ(K) = ((traitNearbyModel ι f).nearbyCycles Λ).obj K` form a bounded constructible
complex on the special fibre `strictChartSpecial ι f`.

The source is SGA 4½, *Th. finitude*, §§3.1–3.2, printed p. 244. There `S` is a strictly local
trait (the spectrum of a henselian discrete valuation ring with separably closed residue field),
`X` is of finite type over `S`, and `F` is a constructible sheaf on the generic fibre `X_η`; its
nearby cycles are formed from its pullback to the geometric generic fibre `X_η̄`. The coefficient
ring is, by the conventions of *Th. finitude* (printed p. 233), a left-noetherian ring killed by an
integer invertible on `S`. Théorème 3.2 states that the sheaves `R^qΨ(F)` are constructible. The
ring `endStrictRing k` is a strictly henselian discrete valuation ring for a finite field `k`
(`isDiscreteValuationRing_endStrictRing`, and the module `StrictTargetTraitStrictlyHenselian`).
Together with the finite cohomological dimension of `Ψ` (SGA 7 XIII, (2.1.13), printed p. 106),
the theorem gives that `Ψ` preserves bounded constructible complexes with such torsion
coefficients.

The Lean statement is a derived form of this theorem, not the theorem itself. Its complexes are
bounded constructible complexes of `ℚ̄_ℓ`-modules on the pro-étale site of the whole chart, and
`Ψ(K)` first pulls `K` back to the geometric generic fibre, so only the restriction of `K` to the
generic fibre matters, as in §3.1. Passing from torsion coefficients to these complexes is part of
the derivation: a bounded constructible `ℚ̄_ℓ`-complex comes by extension of scalars from a
complex over the integers of a finite extension of `ℚ_ℓ`, whose derived reductions modulo the
powers of a uniformizer are bounded constructible torsion complexes, and constructibility of
`Ψ` passes from these reductions to the limit and then to `ℚ̄_ℓ`. The pro-étale categories of
`ℓ`-adic and `ℚ̄_ℓ`-complexes used for this are those of Bhatt–Scholze, *The pro-étale topology
for schemes*, §6.5 (constructible complexes over a complete ring, with constructible reductions
modulo `mⁿ`) and §6.8 (`ℤ_ℓ`-, `ℚ_ℓ`-, `ℤ̄_ℓ`- and `ℚ̄_ℓ`-sheaves, Lemma 6.8.2). Separatedness is
not needed, so the statement does not assume it.

## The reduction

`IsolatedNearbyCyclesSummandReductionStatement` is the implication

`VanishingCyclesAdicProperExchangeStatement → StrictNearbyCyclesBoundedConstructibleStatement →
IsolatedSupportCounitSplitStatement → IsolatedNearbyCyclesSummandStatement`.

It follows Laumon's proof, in the setting of `IsolatedNearbyCycles.md`: a compactification
`X ⟶[j] Z ⟶[ḡ] Y` of `h` and a bounded constructible `K` on `X^nr`.

1. The zero extension `j^nr_! K` is bounded constructible, and `ḡ^nr` is proper, with Cartesian
   special and generic squares. So `VanishingCyclesAdicProperExchangeStatement` makes
   `compactifiedProperExchange` an isomorphism (claim 1).
2. Claim 2 needs none of the three inputs: it uses only the properness of `h_η`.
3. For claim 3, `Ψ_Z(j^nr_! K)` is bounded constructible on `Z_s` by
   `StrictNearbyCyclesBoundedConstructibleStatement`. `Z_s` and `Y_s` are separated and of finite
   type over the residue field of `endStrictRing k`, which is separably closed, and `ḡ_s` is
   proper. `IsolatedSupportCounitSplitStatement` for `p = ḡ_s`, `G = Ψ_Z(j^nr_! K)` and the point
   `x ≫ j_s` splits the third arrow of `isolatedNearbyStalkRestriction`. The other arrows are
   isomorphisms: the first by claim 1, and the fifth because nearby cycles commute with the open
   immersion `j^nr` (SGA 7 XIII (2.1.7.2)). The isolation hypothesis of claim 3 is on the open
   `U` of `X_s`, whose image in `Z_s` is open, and the stalks of `Ψ_Z(j^nr_! K)` and `Ψ_X(K)` agree
   on `X_s`.

## External declarations

Besides the declarations of `IsolatedNearbyCycles` and `VanishingCycles` named above, the module
uses directly the Library's `endStrictRing`, `strictChart`, `strictChartStructure`,
`strictChartSpecial` and `traitNearbyModel`; the weil-conjectures declarations
`AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction`,
`AlgebraicGeometry.ProEtale.CondensedRing.upperStar` (the notation `(f)^*⟦Λ⟧`),
`AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles`,
`AlgebraicGeometry.ProEtale.condensedRingObj`, `AlgebraicGeometry.ProEtale.boundedConstructible`
and `Profinite.padicAlgClRingObj`; and Mathlib's `IsSepClosed`, `IsLocalRing.closedPoint`,
`AlgebraicGeometry.IsProper`, `AlgebraicGeometry.IsSeparated`,
`AlgebraicGeometry.LocallyOfFiniteType`, `AlgebraicGeometry.QuasiCompact`,
`CategoryTheory.IsSplitEpi` and `CategoryTheory.Limits.IsZero`. As in `IsolatedNearbyCycles`, it
switches off the weil-conjectures instances `CategoryTheory.sfbRegularAbMonoidal`,
`CategoryTheory.sfbRegularAbSymmetric` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, and uses the derived categories of
the local instance `HasDerivedCategory.ofIsGrothendieckAbelian`.
