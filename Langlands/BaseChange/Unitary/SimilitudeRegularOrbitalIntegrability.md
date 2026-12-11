# Convergence of regular orbital integrals for unramified unitary similitudes

The module `Langlands.BaseChange.Unitary.SimilitudeRegularOrbitalIntegrability` defines one
proposition and supplies no proof of it. It imports only
`Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma`, and uses the same local
instances as that module: the Borel structure `SimilitudeModel.borelMeasurableSpace` on the
similitude groups and `leftQuotientMeasurableSpace` on coset spaces, with their
`BorelSpace` instances.

## The statement

`UnramifiedSimilitudeRegularOrbitalIntegrability D` is a `def` of type `Prop` with explicit
parameter a datum `D : UnramifiedSimilitudeDatum F n`. Here `F` is a characteristic-zero
non-archimedean local field and `n` a positive natural number, with the universe parameters
of the datum left free. It is the conjunction of two clauses.

**Ordinary clause.** For every `x : D.base.G` with `D.base.IsRegularSemisimple x`, every
Schwartz–Bruhat function `f` on `D.base.G`, every Haar measure `m` on
`twistedCentralizer (MonoidHom.id D.base.G) x` with a proof `hm` of `m.IsMulRightInvariant`,
and every measure `ν` on `LeftQuotient (twistedCentralizer (MonoidHom.id D.base.G) x)` that
is compatible with `D.base.normalizedHaar` and `m` (in the sense of
`Langlands.QuotientIntegration.IsCompatible`, read with the instance `hm`), the orbit
function

```text
twistedOrbitFunction (MonoidHom.id D.base.G) x f : H\G → ℂ,   H g ↦ f(g⁻¹ x g)
```

is integrable for `ν`.

**Twisted clause.** For every `δ : D.upper.G` whose ordered cyclic norm `D.norm δ` is regular
semisimple in the upper group, every Schwartz–Bruhat function `φ` on `D.upper.G`, every
right-invariant Haar measure `m` on `twistedCentralizer D.action.toMonoidHom δ`, and every
compatible `ν` on its coset space, the function `H g ↦ φ(g⁻¹ δ σ(g))` is integrable for `ν`.
Here `σ` is the action of the cyclic generator on the upper group, and
`D.upper.normalizedHaar` is the ambient measure.

`D.base.normalizedHaar` and `D.upper.normalizedHaar` give the hyperspecial compact open
subgroups mass one. Every element and test function is allowed: the proposition covers split
and non-split coefficient algebras, every cyclic degree, and cyclic algebras that are
products of fields.

## Mathematical content

These are the convergence statements for regular semisimple orbital integrals and for
twisted orbital integrals whose norm is regular semisimple, both standard for reductive
groups over local fields. A regular semisimple class is closed in the group, and so is a
twisted class whose norm is regular semisimple. For the twisted classes, the argument goes
through the continuity of the cyclic norm and the closedness of the ordinary class of the
norm.

Once an orbit is closed, the Library's
`Langlands.TraceFormula.isClosedEmbedding_twistedOrbitFunction_id` makes the orbit map
`H\G → G` a closed embedding, for a locally compact, σ-compact Hausdorff group and a
continuous twist. A compatible quotient measure is regular, so it is finite on compact sets.
`Langlands.BaseChange.integrable_twistedOrbitFunction_of_isClosedEmbedding` then gives the
integrability of the orbit function of any continuous compactly supported function, and
Schwartz–Bruhat functions are such. For general linear groups over a cyclic unramified
étale algebra, the Library proves the corresponding closed embedding at norms associated to
regular semisimple elements, as
`Langlands.BaseChange.Unitary.UnramifiedEtaleCoordinates.isClosedEmbedding_regularNormOrbit`
in `Langlands.BaseChange.Unitary.SimilitudeEtaleNormOrbits`.

## Use

`RegularStableMatching` in `Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma`
requires, for every compatible choice of quotient measures, that the ordinary orbit function
at every representative of the stable class and the twisted orbit function at every
representative of the norm fibre be integrable. The representatives of the stable class of a
regular semisimple `γ` are regular semisimple. Those of the norm fibre have norm conjugate
to the scalar extension of `γ`, which is regular semisimple. This proposition gives those
integrability conjuncts for every test function, independently of any matching.
