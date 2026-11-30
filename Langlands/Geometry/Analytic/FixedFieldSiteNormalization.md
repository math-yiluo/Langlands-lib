# Passing between compatible, saturated and varying-field tests

`fixedFieldSaturationOver` sends a test object over a compatible analytic
base to its saturated presentation and applies actual saturation to each
triangle. It is fully faithful because saturation on the localized analytic
categories is fully faithful. For a structural property invariant under
isomorphism, a saturated test arrow can be represented by choosing a
compatible presentation of its domain and lifting the resulting arrow to
the compatible base. Thus `fixedFieldSaturationOver` is essentially
surjective for the étale and quasi-étale properties. The functor of
underlying topological spaces agrees with `fixedFieldSiteSpaces` by
`localizedSaturationEquivalence_spaceFunctor`.

`fixedFieldEtaleInclusion_essSurj` and
`fixedFieldQuasiEtaleInclusion_essSurj` apply the normalized test-arrow
representatives over the field of the base. They use
`GroundFieldExtensionEtaleStatement` to transport the respective
properties. An arrow between two fixed-field quasi-étale tests in the
varying-field site has identity coefficient map by commutativity of its
triangle over the base. The identity-field map lift gives fullness of
`fixedFieldQuasiEtaleInclusion`, and faithfulness follows from faithfulness
of the analytic fibre inclusion. The varying-field inclusion gives the
same spaces and maps as `fixedFieldSiteSpaces` on the quasi-étale tests.

## Sources

- Berkovich, *Étale cohomology for non-Archimedean analytic spaces*
  (1993), §1.4, printed p. 30 (PDF p. 27), for the varying-field category
  and its fixed analytic fibres. Corollary 3.3.8, printed p. 63 (PDF
  p. 60), gives preservation of étaleness under ground-field extension.
  Literature ID `berkovich-1993-etale-cohomology`, SHA-256
  `06b42aca1c8f237e607d2cf1f15a41fdc9718324a4dc9fd5bce66574254bb91c`.
- Berkovich, *Vanishing cycles for formal schemes* (1994), §3,
  Lemma 3.1(i), printed p. 544 (PDF p. 6), gives preservation of
  quasi-étaleness under ground-field extension. Literature ID
  `berkovich-1994-vanishing-cycles-formal-schemes`, SHA-256
  `f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`.
- Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*
  (1996 manuscript), §§1.1–1.2, printed and PDF pp. 1 and 3, uses the
  fixed-field fibre and the two kinds of tests. Literature ID
  `provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
  folder SHA-256
  `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
  PDF SHA-256
  `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.
