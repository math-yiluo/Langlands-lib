# Semilinear quasi-étale global cohomology

## Setting

`X` is an analytic space over a complete ultrametric field in
`SpaceOverField`, and `ρ : G →* Aut X` is a homomorphism from a group `G`
with a topology. `smoothCohomology`, `globalRepComparison`,
`globalDerivedComparison`, the paracompact proposition and the two compact
propositions also assume that `G` is a topological group (`IsTopologicalGroup G`).
The two restricted-cohomology declarations take only the topology. Automorphisms
in `SpaceOverField` may act on the ground field, so the action is
semilinear. The coefficients are module sheaves over an arbitrary
commutative ring `R` in the universe `max (u + 1) (v + 1) z w`, which
contains the sites and the acting group. Berkovich works with abelian
sheaves. That case is `R = ULift ℤ`, the integers lifted to the coefficient
universe; the literal Lean integers lie in a smaller universe. The
propositions are stated for every such `R`.

Hausdorffness, paracompactness or compactness of `X`, and continuity of
the action (`IsContinuousSemilinearAction ρ`, the affinoid tests at the
identity of `G`), are premises of the propositions below. They are not
standing assumptions of the module.

The site is the twisted site `twistedTopology ρ (varyingFieldQuasiEtaleTopology X)`
of quasi-étale arrows into `X`. The ordinary topology
`varyingFieldQuasiEtaleTopology` is defined in
`GroundFieldChangingQuasiEtaleSite`. Its covering test is the Library's
compact Hausdorff probe test. A sieve on `U` covers when, for every arrow
`C ⟶ U` of the site with `C` compact Hausdorff, the pulled-back sieve
contains a finite family of arrows from compact Hausdorff objects that is
jointly surjective on the points of `C`.

Berkovich, *Vanishing cycles for formal schemes*, Invent. Math. 115 (1994),
§3, printed p. 544 (PDF p. 6), works over one fixed field `k` and uses a
different covering rule. A family `f_i : U_i → U` covers when each point
of `U` has a neighbourhood of the form `f_{i_1}(V_1) ∪ … ∪ f_{i_n}(V_n)`
for affinoid domains `V_j ⊂ U_{i_j}`. The Library relates the two rules
through normalization and saturation of the ordinary sites. On a Hausdorff
object of the saturated fixed-field site,
`compactProbeQuasiEtaleHausdorffComparison` shows that a sieve covers in
the compact-probe topology exactly when, for every point `x`, a finite
family of chart images along arrows of the sieve has a union that is a
neighbourhood of `x`. The equivalences
`fixedFieldSaturationQuasiEtale_isDenseSubsite` and
`fixedFieldQuasiEtaleInclusion_isDenseSubsite` (the latter given
`GroundFieldExtensionEtaleStatement`, proved as
`SaturatedAtlasPresentation.groundFieldExtensionEtale`) preserve and
reflect covering sieves and keep underlying spaces, so the comparison
applies to the fixed-field representative of a Hausdorff varying-field
test. The Library does not state the composite as one theorem, and this
module uses none of these comparisons.

The smooth sheaves form the category
`S = (semilinearCompactLiftSystem ρ).DiscreteSheaf`: sheaves on the twisted site
such that for every compact Hausdorff test object, every admissible
semilinear lift on an open subgroup `H` of `G` and every section, some open
subgroup of `G` contained in `H` fixes the section. Since `G` is a
topological group, this says that the stabilizer of the section is open in
`H`.

This differs from Definition 1.4.1 of the source in how the action on a
test is chosen. There, for a quasi-étale morphism `U → X` with compact `U`,
Key Lemma 7.2 of Berkovich 1994 (printed p. 560) extends the action of
`G` on `X` canonically to a continuous action of an open subgroup `G_U` on `U`, and
the action of `G_U` on the sections over `U` must be discrete. The Lean
test ranges over every admissible lift that exists on a compact Hausdorff
test object. It imposes nothing on a compact test without an admissible
lift. Two inputs relate the two conventions and are not proved in the
Library: every compact test carries an admissible lift, and any two
admissible lifts on the same test agree on some common open subgroup.

## Hypothesis taken and not proved

Everything from `smoothCohomology` on takes the instance
`(semilinearCompactLiftSystem ρ).HasFiniteEquivariantRefinements` for the
twisted compact-probe topology. It makes the discrete sheaves an abelian
category with exact inclusion into all sheaves and with enough injectives
(`discreteSheaf_abelian`, `discreteSheaf_enoughInjectives`). The module does
not prove this instance. Its field `exists_refinement` starts from an
object that already carries an admissible lift: every covering sieve of
such an object contains a finite family of objects with admissible lifts,
each arrow locally equivariant, that generates a covering sieve. It says
nothing about the existence of lifts or about agreement of different lifts,
the two inputs above. In the source, finite compact refinements are made
equivariant by restricting the canonical actions to a common open
subgroup.

## The model and the groups of the source

The functors below are the derived ordinary, smooth and invariant global
sections of the Library's model: sheaves on the twisted compact-probe site,
the smooth sheaves `S` and restriction to the ordinary site. Reading them
as the groups `H^q(X, b^*F)`, `H^q(X{G}, F)` and `H^q(X(G), F)` of
Theorem 1.6.1 of the source requires more than the comparison of covering
rules above. It requires an identification of `S` with the source's
quasi-étale `G`-sheaves of Definition 1.4.1 and, through the equivalence of
Theorem 1.4.2 given by the inverse image along `b`, with sheaves on
`X(G)`, compatible with restriction to the ordinary site and with the
section functors of §1.2. The Library does not prove such an
identification for this site. The propositions below are about the model.

## Functors

Write `ιS` for the inclusion of smooth sheaves into module sheaves on the
twisted site, and `b^*` for restriction along the inclusion of the
ordinary site over `X` into the twisted site.

- `restrictedCohomologyRep q` first applies `ιS`. It then takes the `q`-th
  right derived functor of the global sections representation on the
  twisted site (`sheafGlobalRepDerived`). The twists keep the action of `G`
  on cohomology.
- `restrictedCohomologyForgetIso q` identifies the underlying module of
  `restrictedCohomologyRep q` with a three-step composite: `ιS`, then
  restriction `b^*` to the ordinary site, then the `q`-th derived functor
  of sections over `X` (`sectionsDerived`). This is the model's ordinary
  quasi-étale cohomology of the restriction. It uses exactness of
  restriction and the fact that restriction preserves injectives.
- `smoothCohomology q` is the `q`-th right derived functor, computed with
  injective resolutions among smooth sheaves, of smooth global sections.
  Smooth global sections are `ιS` followed by the smooth vectors of the
  global sections representation (`exactGlobalDerived`). It corresponds
  to Berkovich's `H^q(X{G}, F)` only through the identification described
  in "The model and the groups of the source".
- `globalRepComparison q` is the canonical map of representations from
  `smoothCohomology q` to `restrictedCohomologyRep q`
  (`exactGlobalRepComparison`).
- `globalDerivedComparison` is a map in the bounded below derived category
  of modules. Its source is the complex of derived smooth global sections
  with the action forgotten. Its target is the derived section complex
  over `X` of the restriction. It is the composite of three maps: the
  postcomposition isomorphism for the forgetful functor, the map induced
  by the inclusion of smooth vectors into global sections, and the derived
  comparison for the exact restriction (`exactGlobalComplexComparison`).

## Statements

`SemilinearQuasiEtaleParacompactGlobalComparisonStatement` assumes that
`G` is a topological group, `X` is Hausdorff and paracompact, and the action
is continuous. It
states that in every degree `q` the canonical comparison
\[
R^q(\Gamma_X \circ b^*) \;\longrightarrow\; (R^q\Gamma_X) \circ b^*
\]
is an isomorphism of module-valued functors on smooth sheaves. The left
side derives ordinary sections over `X` of the restriction, with injective
resolutions among smooth sheaves. The right side is the model's ordinary
quasi-étale cohomology of the restriction. The map is
`ExactBaseChange.compComparisonNatTrans` for the exact functor
`exactRestriction` (`ιS` followed by `b^*`) and ordinary sections over `X`.

`SemilinearQuasiEtaleCompactGlobalComparisonStatement` is a conjunction.
Under compactness and Hausdorffness of `X` (`IsCompactHausdorff X`) and
continuity of the action, its first part says two things. In every degree,
`globalRepComparison q` is an isomorphism of representations. For every
choice of derived categories of smooth representations and of modules,
`globalDerivedComparison` is an isomorphism. The second part is
`SemilinearQuasiEtaleCompactGlobalSpectralSequenceStatement`.

`SemilinearQuasiEtaleCompactGlobalSpectralSequenceStatement` has the same
premises. For a smooth sheaf `F`, it applies the covariant hyperext
spectral sequence from the trivial smooth representation to the derived
smooth global sections of `F`. It asserts:

- each ordinary cohomology representation `restrictedCohomologyRep q F` is
  smooth;
- the term in position `(p, q)` of the second page is additively
  isomorphic to `Ext^p` from the trivial smooth representation to that
  smooth representation, that is, to its smooth group cohomology;
- the sequence abuts, with the first-quadrant truncation filtration, to
  the derived invariant global sections `exactInvariantGlobalDerived` on
  `S`. These correspond to Berkovich's `H^{p+q}(X(G), F)` only through the
  identification of `S` with sheaves on `X(G)` described above.

The derived categories of smooth representations and of modules have
independent localization universes. The coefficient universe contains the
sites and the acting group; the abelian case of the source is
`R = ULift ℤ`.

## Sources

Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*, retained
`Equish_1996` manuscript, Theorem 1.6.1(i)–(ii) and its proof, printed and
PDF pp. 13–14, for the quasi-étale case of both statements. There `X` is a
`G`-space: a Hausdorff analytic space with a continuous action of a
topological group, as in §1.1. In part (i) `X` is paracompact and the
sheaves are abelian. Part (ii) gives, for compact `X`,
`H^q(X{G}, F) ≅ H^q(X, b^*F)` and the spectral sequence
`E_2^{p,q} = H^p(G, H^q(X, b^*F)) ⇒ H^{p+q}(X(G), F)`. The proof of (i) in
the quasi-étale case first treats compact bases and then uses change of
site to reach paracompact bases. The derived comparison above restates the
degreewise isomorphism of (ii) through homology of the canonical map of
bounded below complexes. The global section functors and the semilinear
action come from §§1.1–1.2, pp. 1–4, and the compact-object lifts and
smooth sheaves from §1.4, Definition 1.4.1 and Theorem 1.4.2, pp. 7–9.
The source states its theorem for its groups. The propositions here state
the same shapes for the Library's model, and transferring them to the
source's groups needs the identification described in "The model and the
groups of the source". Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.

Berkovich, *Vanishing cycles for formal schemes*, Invent. Math. 115
(1994), §3, printed p. 544 (PDF p. 6), for the ordinary quasi-étale
covering rule, which is compared above with the compact Hausdorff probe
test, and Key Lemma 7.2, printed p. 560 (PDF p. 22), which the source uses
in §1.4 for the canonical actions of open subgroups on compact tests. Literature ID
`berkovich-1994-vanishing-cycles-formal-schemes`, SHA-256
`f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`.
