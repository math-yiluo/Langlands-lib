# Quasi-étale test objects over varying ground fields

`varyingFieldQuasiEtale` closes the fixed-field quasi-étale arrows under
isomorphism of arrows in `SpaceOverField`. A witness is an actual morphism
in a fixed-field compatible localization whose saturated image is quasi-étale,
together with an isomorphism from its image under `fixedFieldMap` to the given
arrow. Each such test arrow induces an isometric isomorphism on the ground
fields. The inclusion from the étale site uses the fixed-field implication
from étale to quasi-étale on the same witness.

The arrows of `VaryingFieldQuasiEtaleSite X` are all analytic triangles over
`X`. Its `varyingFieldQuasiEtaleSpaces` functor records their actual
underlying spaces and continuous maps. A sieve on `U` covers in
`varyingFieldQuasiEtaleTopology` if its pullback along each arrow
`C ⟶ U` with compact Hausdorff domain contains a finite jointly
surjective family from compact Hausdorff domains. The identity, further
pullback, and composition of finite jointly surjective families give the
three topology axioms. The identity probe of a compact Hausdorff `U` also
extracts such a family inside every covering sieve on `U`.

The test is the varying-field form of the fixed-field
`compactProbeQuasiEtaleTopology`. Comparing the varying-field site with
the fixed-field site over a specified field entails transporting quasi-étale
arrows and their covering families along isometric changes of that field.

Berkovich, *Vanishing cycles for formal schemes* (1994), §3, printed p. 544
(PDF p. 6), defines the quasi-étale site using fixed-field test arrows and
finite unions of chart-domain images that are neighbourhoods. Literature ID
`berkovich-1994-vanishing-cycles-formal-schemes`, SHA-256
`f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`.
Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*, retained
`Equish_1996` manuscript, §1.1, printed and PDF p. 1, gives the category of
analytic spaces with varying fields. Section 1.2, p. 3, uses quasi-étale
test arrows over a space with a semilinear action. The compact-probe
construction uses these sites with the covering test above. Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.
