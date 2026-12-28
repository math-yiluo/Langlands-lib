# Equality of stable Lie integrals in tangent and section coordinates

`Langlands.Endoscopy.Weighted.lieSectionIntegral` proves
`LieSectionIntegralStatement`, with `Ngo.LieSectionCoordinatesStatement`
as its stated premise. The argument compares the two Library definitions of
the orbital sum, before any discriminant normalization.

For the extension $L/F$, use `LieSection.chart` on geometric Lie vectors.
It is injective, respects coefficient automorphisms and the adjoint action,
and carries the extension of the base vector to its fixed section. Thus
`LieSection.classes` gives a bijection $E$ of the tangent and section
class sets and representatives on the section side with the same
transporters. This proves the required finiteness. In particular no
finiteness assumption on the degree of the extension is used.

On rational Lie vectors take the composite $f$ of extension and this
chart. Injectivity follows from injectivity of field extension on tangent
kernels. By `GeometricLie.extend_smul` the map intertwines rational
conjugation with the action of the fixed subgroup via
`GaloisPoint.rationalFixedHomeomorph`. For each class $c$,
`GeometricLie.extend_endpoint` and the transporter equality identify
$f(p_c)$ with the section endpoint for $E(c)$.

Apply `LieSection.liftSum` to these data. `LieSection.model` compares the
ambient Haar measures and `LieSection.unit` the unit tests. The given
torus identification provides the fixed stabilizer homeomorphism.
The commutative geometric isotropy allows conjugation along the chosen
transporters. `LieSection.automorphism` ensures these identifications and
the potentially different ones in the input measures give the same
stabilizer measures. This constructs a normalized family whose sum is the
specified sum of rational orbital integrals.

Finally, `coefficientStabilizerEquiv_extend` identifies the inclusion from
this fixed stabilizer with `sectionIsotropy`. Hence `stableLieIntegral_eq`
applies to the constructed family and yields the desired equality. The
proof does not assert integrability or a fundamental lemma.
