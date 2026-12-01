# Local lifts on compact semilinear quasi-étale tests

## Setting

`X` is an analytic space over a complete ultrametric field in
`SpaceOverField`, and `ρ : G →* Aut X` is a homomorphism from a group `G`
with a topology. All three declarations below assume that `G` is a
topological group. They also take as premises that `X` is Hausdorff and
that `ρ` satisfies `IsContinuousSemilinearAction`. Automorphisms in
`SpaceOverField` keep their action on the ground field.

The tests are objects `U` of `VaryingFieldQuasiEtaleSite X` whose domain
is compact Hausdorff (`IsCompactHausdorff U.left`). A lift
`SemilinearActionLift ρ U.hom` consists of three pieces of data:

- an open subgroup `H` of `G`;
- a homomorphism from `H` to the automorphisms of the domain, which
  satisfies `IsContinuousSemilinearAction`;
- equivariance: `a(g) ≫ U.hom = U.hom ≫ ρ(g)` for `g ∈ H`.

`a.AgreeOn b N` means that the open subgroup `N` lies in both acting
subgroups and the two actions are equal on `N`.

## The two geometric propositions

The module states these as propositions and does not prove them.

`SemilinearCompactQuasiEtaleActionLiftStatement` asserts two things for
every compact Hausdorff test `U`: a lift exists, and for any two lifts
`a`, `b` some open subgroup `N` satisfies `a.AgreeOn b N`.

`SemilinearCompactQuasiEtaleLiftCompatibilityStatement` takes compact
Hausdorff tests `U`, `V`, an arrow `f : V ⟶ U` over `X`, a lift `a` on `U`
and a lift `b` on `V`. It asserts that there is an open subgroup `N`,
contained in the subgroups of both lifts, such that
`b(g) ≫ f.left = f.left ≫ a(g)` for every `g ∈ N`.

In the source, both assertions come from Berkovich's Key Lemma for
compact quasi-étale morphisms. For the compatibility, `b(g) ≫ f.left` and
`f.left ≫ a(g)` are two perturbations of `f.left` with the same composite
to `X`, by equivariance. The uniqueness clause of the Key Lemma makes them
equal for `g` in a small enough open subgroup. The module formulates these
assertions with the Library's semilinear affinoid tests and does not
formalize this argument.

## The refinement theorem

`semilinearCompactLiftSystem_hasFiniteEquivariantRefinements` proves the
instance `(semilinearCompactLiftSystem ρ).HasFiniteEquivariantRefinements`
for `varyingFieldTwistedQuasiEtaleTopology ρ`. Besides the topological
group, Hausdorffness and continuity, it takes three hypotheses:

- `GroundFieldExtensionEtaleStatement`: ground-field extension preserves
  étale and quasi-étale arrows. The Library proves this as
  `groundFieldExtensionEtale` in `GroundFieldExtensionEtaleProof`;
- `SemilinearCompactQuasiEtaleActionLiftStatement ρ`;
- `SemilinearCompactQuasiEtaleLiftCompatibilityStatement ρ`.

The conclusion is as follows. Take a test `U` with an admissible local
action of an open subgroup `H` (one coming from a lift `l` on a compact
Hausdorff test), and a covering sieve `S` on `U` in the twisted site.
Then `S` contains a finite family `f_i : V_i ⟶ U` with three properties:
each `V_i` carries an admissible local action, each `f_i` is locally
equivariant, and the family generates a covering sieve.

The proof proceeds in four steps.

1. The sieve `S`, pulled back to the ordinary site, covers for
   `varyingFieldQuasiEtaleTopology`.
2. `varyingFieldQuasiEtaleCompactRefinements`, in
   `FixedFieldSiteCoveringComparison`, gives a finite family in `S` with
   compact Hausdorff sources whose generated sieve covers. That result
   uses the ground-field extension hypothesis.
3. The lift proposition chooses a lift on each `V_i`. The compatibility
   proposition, applied to `f_i`, `l` and the chosen lift, gives an open
   subgroup `N`. Intersecting `N` with `H` gives local equivariance in the
   twisted category.
4. The family generates a covering sieve in the twisted site because its
   ordinary arrows generate one on the compact-probe site.

## Covering test

The topology `varyingFieldQuasiEtaleTopology` from
`GroundFieldChangingQuasiEtaleSite` is the Library's compact Hausdorff
probe test. A sieve on `U` covers when, for every arrow `C ⟶ U` of the
site with `C` compact Hausdorff, the pulled-back sieve contains a finite
family of arrows from compact Hausdorff objects that is jointly surjective
on the points of `C`.

Berkovich, *Vanishing cycles for formal schemes*, §3, printed p. 544, works
over one fixed field `k`. A family `f_i : U_i → U` covers when each point
of `U` has a neighbourhood `f_{i_1}(V_1) ∪ … ∪ f_{i_n}(V_n)` for affinoid
domains `V_j ⊂ U_{i_j}`.

The Library relates the two rules through normalization and saturation of
the ordinary sites. On a Hausdorff object of the saturated fixed-field
`QuasiEtaleSite`, `compactProbeQuasiEtaleHausdorffComparison` shows that a
sieve satisfies the compact-probe test of `compactProbeQuasiEtaleTopology`
exactly when, for every point `x`, there is a finite family of chart images
along arrows of the sieve whose union is a neighbourhood of `x`. The charts
are those of the chosen presentations. The topology
`fixedFieldCompactProbeTopology` on the compatible fixed-field quasi-étale
tests is induced from that topology along saturation, an equivalence, and
`fixedFieldSaturationQuasiEtale_isDenseSubsite` shows that saturation
preserves and reflects covering sieves. Given
`GroundFieldExtensionEtaleStatement`, proved in the Library as
`SaturatedAtlasPresentation.groundFieldExtensionEtale`,
`fixedFieldQuasiEtaleInclusion_isDenseSubsite` does the same for the
inclusion of the fixed-field tests into `varyingFieldQuasiEtaleTopology`.
That inclusion is an equivalence. Both equivalences keep the underlying
topological spaces, so every Hausdorff object of the varying-field site is
isomorphic to the image of a Hausdorff fixed-field test, and the
chart-neighbourhood comparison applies to the transported sieve on its
saturation. The Library does not state this composite as a single theorem.
`varyingFieldQuasiEtaleCompactRefinements`, used in step 2 above, is proved
by transporting finite compact refinements along the same two equivalences.
This module does not use the chart-neighbourhood comparison.

## Sources

Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*, retained
`Equish_1996` manuscript. In §1.1, printed and PDF pp. 1–2, all analytic
spaces are Hausdorff, `G` is a topological group, and the action on the
base is continuous for the topology of the automorphism group. The
Library's affinoid tests stand in for that topology, and their comparison
with the source's compact-domain criterion is a separate assertion.
Section 1.4, pp. 7–9, extends the action canonically to an open subgroup
on each compact quasi-étale `U → X`. It restricts such actions to common
open subgroups, and it uses them for finite compact covers in the proof of
Theorem 1.4.2. Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.

Berkovich, *Vanishing cycles for formal schemes*, Invent. Math. 115 (1994).
Section 3, printed p. 544 (PDF p. 6), supplies the ordinary quasi-étale
covering rule compared above. Section 7, Key Lemma 7.2, printed p. 560
(PDF p. 22), covers a quasi-étale `f : U → X` with compact `U`. For small
enough `ε` there is `δ` such that, for every cartesian or commutative
square with `φ : V → U` over `ψ : Y → X`, every `ψ'` within `δ` of `ψ`
lifts to a unique `φ'` within `ε` of `φ` keeping the square cartesian or
commutative. This is the source of the existence and uniqueness
assertions above. Literature ID
`berkovich-1994-vanishing-cycles-formal-schemes`, SHA-256
`f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`.
