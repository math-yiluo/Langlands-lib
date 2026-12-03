# The normalized parabolic functors in degree one

`Langlands.KazhdanPatterson.orderOneParabolicFunctors` proves
`OrderOneParabolicFunctorsStatement` at universes `u` and `v`. The two natural
isomorphisms apply to every block shape over a nonarchimedean local field,
including the empty shape in rank zero.

The continuous equivalence `orderOneCoverEquiv` restricts to the preimage
parabolic and Levi. Its restriction to the lifted radical is onto the
ordinary radical because the radical section projects to the original
radical element. Injectivity of projection then identifies each lift of
such an element with the section value. Decomposing a covered parabolic
element as a radical element times a Levi element identifies the covered
Levi projection with the matrix block projection.

`GroupTransport.closedRestrictCharacter_transport` carries the Haar modulus
on the covered Levi to the ordinary embedded Levi. The all-field equality
`Parabolic.localFieldGeneralLinearModulusCompatibility`, evaluated on that
Levi inside the parabolic, gives the explicit determinant modulus. Taking
the positive square root gives the induction normalization. Precomposition
by inverse projection identifies the two inducing-function spaces and their
right actions. Both functors act on intertwiners by postcomposition, which
proves naturality by evaluation.

For Jacquet restriction, `Jacquet.Localization.transportEquiv` carries a
vector class to the class of the same vector along the radical equivalence.
`Jacquet.Localization.trivialEquiv` identifies the localization at the
trivial character with ordinary coinvariants. The Levi actions on these
classes agree by the inverse square-root identity and the compatibility of
the embedded Levi with projection. Both functors send the class of a vector
to the class of its image under the given intertwiner.

The normalization is the one in Kaplan, Lapid and Zou, *Classification of
irreducible representations of metaplectic covers of the general linear
group over a non-archimedean local field*, §5.1, p. 1067. The retained journal
PDF is `kaplan-lapid-zou-2023-classification`, SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`, PDF p. 27.
[DOI 10.1090/ert/659](https://doi.org/10.1090/ert/659)
