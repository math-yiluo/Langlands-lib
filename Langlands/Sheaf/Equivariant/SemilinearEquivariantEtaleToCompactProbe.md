# Change of site on equivariant semilinear tests

## Setting

`G` is a group with a topology, and `X` is an object of
`SemilinearGSpace G`. Such an object is an action of `G` in
`SpaceOverField` whose underlying space is Hausdorff and whose action
satisfies the affinoid tests of `IsContinuousSemilinearAction`. The
coefficients are sheaves of modules over a commutative ring `R`.

The two sites have the same kind of objects (equivariant arrows into `X`)
but different arrow classes and covering rules.

- `semilinearEquivariantEtaleTopology X` on `SemilinearEquivariantEtaleSite X`.
  The structural arrows satisfy `varyingFieldEtale`. A family covers when
  its underlying ordinary family is jointly surjective, after forgetting the
  action with `SemilinearGSpace.forgetOver`.
- `semilinearEquivariantQuasiEtaleTopology X` on
  `SemilinearEquivariantQuasiEtaleSite X`. The structural arrows satisfy
  `varyingFieldQuasiEtale`. A family covers when its underlying arrows
  generate a covering sieve for `varyingFieldQuasiEtaleTopology`.

`SemilinearEquivariantEtaleSite.toQuasiEtaleSite` (written `i` below) keeps
the equivariant triangle and regards its étale structural arrow as
quasi-étale.

The ordinary topology `varyingFieldQuasiEtaleTopology`, from
`GroundFieldChangingQuasiEtaleSite`, is the Library's compact Hausdorff
probe test. A sieve on `U` covers when, for every arrow `C ⟶ U` of the
site with `C` compact Hausdorff, the pulled-back sieve contains a finite
family of arrows from compact Hausdorff objects that is jointly surjective
on the points of `C`.

Berkovich, *Vanishing cycles for formal schemes*, Invent. Math. 115 (1994),
§3, printed p. 544 (PDF p. 6), works over one fixed field `k` and uses a
different covering rule. A family `f_i : U_i → U` covers when each point
of `U` has a neighbourhood of the form `f_{i_1}(V_1) ∪ … ∪ f_{i_n}(V_n)`
for affinoid domains `V_j ⊂ U_{i_j}`.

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
This module uses none of these comparisons.

## Functors

`semilinearEquivariantEtaleToCompactProbeInverseImage` is the inverse
image `μ_G^*` from étale to quasi-étale module sheaves. It is the
composite of three steps:

1. forget that the étale sheaf is a sheaf (`sheafToPresheaf`);
2. take the left Kan extension along `i.op`. Its value at a quasi-étale
   object `U` is the colimit of the presheaf indexed by the opposite of the
   category of arrows `U ⟶ i V` with `V` an equivariant étale object;
3. sheafify for the quasi-étale topology.

The coefficient universe contains the test sites and the comma categories
indexing the colimits. This gives both the colimits and the
sheafification.

`semilinearEquivariantCompactProbeRestriction hμ` takes a proof `hμ` that
`i` is continuous. It restricts a quasi-étale module sheaf to the
equivariant étale tests. `semilinearEquivariantEtaleToCompactProbeAdjunction hμ`
makes the inverse image left adjoint to this restriction.

## Statement

`SemilinearEquivariantEtaleToCompactProbeStatement` assumes that `G` is a
topological group. It asserts that there is a proof `hμ` of continuity of
`i` with two properties:

- the inverse image preserves finite limits;
- if every quotient of `G` by an open subgroup is small in the universe
  `max u v` of the analytic spaces (`OpenQuotientsSmall`), then for every
  étale module sheaf `F` the unit of the adjunction, from `F` to the
  restriction of `μ_G^* F`, is an isomorphism.

Invertibility of the unit is equivalent to full faithfulness of the
inverse image. The size condition is a premise of the unit assertion, not
a standing assumption.

## Sources

Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*, retained
`Equish_1996` manuscript. In §1.1, printed and PDF pp. 1–2, a `G`-space is
a Hausdorff analytic space with a continuous action of a topological
group. The Lean objects use the affinoid tests of
`IsContinuousSemilinearAction`. Their comparison with the source's
general compact-domain criterion is a separate assertion.

Section 1.2, p. 3, defines the equivariant étale and quasi-étale sites,
with coverings detected after forgetting the action. It gives the
morphism of sites `μ_G : X(G)_qét → X(G)_ét` and describes the inverse
image as the sheaf associated with the colimit presheaf over the opposite
of the comma category. Corollary 1.4.3, p. 10, gives `F ≅ μ_* μ^* F` for
every `F` in the étale topos, and hence full faithfulness of `μ^*`. The
source states these in the topos, for sheaves of sets. The proposition
states the module-sheaf form on the actual semilinear test
categories. Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.

Berkovich, *Vanishing cycles for formal schemes*, §3, printed p. 544
(PDF p. 6), for the ordinary quasi-étale covering rule, which is compared
above with the compact Hausdorff probe test. Literature ID
`berkovich-1994-vanishing-cycles-formal-schemes`, SHA-256
`f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`.
