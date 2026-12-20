# From normalized GL descents to a finite action on induced sections

`PacketTable.Transfers.Operators.SignedActionApplicationStatement` combines
[the product test criterion](LeviSignedTrace.md) with the [finite action
construction](MultiplicativeActionStatement.md) on `R.Space p c`. This is a
conditional application of the multiplication argument used in [AGIKMS,
§1.10, p. 32 and §6.2, p. 104](https://arxiv.org/abs/2410.13504v3). It
separates the single-factor choices, the transfer conditions on the Levi,
and the normalized unpaired operators.

## Input on the GL models

For each label $b$ occurring in `p.gl`, `GeneralLinear.Sources` supplies
one `StandardSource`. Its group automorphism $\theta_b$ is specified in
advance. It has a Whittaker functional on a standard representation, an
involutive `WhittakerTwist` preserving the functional, and a projection onto
the **chosen** irreducible GL model. `TwistedGL.IsStandardProjection`
requires a nonzero surjection, the irreducible head property and proportionality
of all maps to that target. The theorem first produces `U : R.linear.Twists p`
whose group maps are $\theta$ and whose linear maps descend in the sense of
`TwistedGL.IsArthurDescent`. In particular, each such operator commutes with
projection using *every* intertwiner to that target. Repeated copies have the
same normalization.

## Action and its hypotheses

For these choices require second countability of the factors, `SignedLifts`,
involutivity of the appearing group automorphisms, residual ECR2 and the
`ProductIdentity` of [the trace statement](LeviSignedTrace.md) for every
signed permutation and full residual representative. Require the packet
pairing to be constant on each residual label fibre. This allows repeated
labels. Require `NormalizedUnit` and, for every class, translated operators
satisfying `Natural` and `Composes` on the given induced models.

For each residual class $c$ the conclusion supplies

$$
 A_c : p.\mathrm{Normalizer} \longrightarrow
 \mathrm{End}_{\mathbf C}(R.\mathrm{Space}\ p\ c)
$$

as a monoid homomorphism with $A_c(p.\mathrm{word}(z))$ equal to the
actual `R.selfMap p z c`. All normalized unpaired operators and paired
self-maps are bijective. Each self-map has a positive power equal to one,
which is the finite-order input of `ActsOfALIRStatement`. This implication
uses no scalar relation for constituents of the induced representation.

### Values of sections and residual generators

`RebasedValues` expresses how the same value is recovered on replacing a
representative by its left multiple by a Levi element $l$. Apply the
inverse factor through the Weyl translate on the unpaired output and
multiply the extension on the left by $\pi_c(l)$. This is a formula on
sections, conditional on that convention for the unpaired output. It does
not compare independently supplied analytic normalizations.

`ResidualValues` specializes this description to the residual element $b$,
the identity Weyl permutation and $l=(1,\epsilon)$. At an occurrence $k$
of $c$ the raw value is $\pi_c(l^{-1})f(g)$, the extension is
$\chi_k(b)\pi_c(l)$, and $A_c$ on the residual generator multiplies the
section by $\chi_k(b)$. These are the `standard` and `extend` formulas of
`CoTempered.Presentation.Residual` in Levi coordinates. They hold for
any $\epsilon$, so one may choose $1$ on the identity component and the
specified outer involution on the other component. To build a presentation
of `CoTempered.MaximalReduction` one must still supply its group and
parabolic identifications, the actual outer involution with its component
condition, and the packet and summand data. The generator and projection
formulas for the signed group are in `NormalizerGroup`.

### Scope at regular parameters

This implication concerns fixed values of operators. To apply it in the
tempered case one must identify the normalized values and their laws at
the tempered parameter. For a smaller mixed presentation or the co-tempered
case the corresponding specializations, including all required translates,
must be justified there as well. In particular a meromorphic composition
identity alone does not justify specialization at a possible pole. The
statement requires the unpaired laws on the actual spaces in all three
cases. Bijectivity at those values follows from the action, independently
of a proof of analytic regularity. See the discussion of §1.7 in the
[unpaired hypotheses](MultiplicativeActionStatement.md).
