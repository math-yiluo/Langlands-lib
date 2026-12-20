# Specializing the connected scalar removal to packets

`Langlands.Endoscopy.Generic.removal` proves `RemovalStatement`, the
specialization of the connected scalar removal of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets*, arXiv:2410.13504v3, Appendix D, §§D.1–D.2, pp. 180–182, to the
Levi packet and the endoscopic packet. It is
`removalOfConnected connectedRemoval`, where
`Tempered.connectedRemoval` is the Library proof of
`Tempered.ConnectedRemovalStatement`. The theorem `removalOfConnected`
derives `RemovalStatement` from `ConnectedRemovalStatement`. Its proof is
a single application of that statement, with no further mathematical
argument.

## The instantiation

Apply `ConnectedRemovalStatement` to the given group $G$, Haar measure
$\mu$, parabolic $P$, Levi quotient $q$ and character $\delta$, and to the
following data.

- Whittaker data: $(U,\chi)$ is $(w.U, w.\chi)$ and $(U_M,\chi_M)$ is
  $(w_M.U, w_M.\chi)$.
- Levi family: $\rho$ is `Qₘ.characters`, the character family of the
  members `Qₘ.π` of the Levi packet. The pairing $d_M$ is
  `Qₘ.pairing.value`, and $W$ is the given automorphism of $M$.
- Levi genericity: the hypothesis `SmoothConjecture wₘ Qₘ` is by
  definition `SmoothStrong wₘ.U wₘ.χ Qₘ.π Qₘ.pairing.value`. This is the
  `SmoothStrong` hypothesis of the connected statement for these data.
- Fixed inductions: the induced family `fixedInduction P q δ Qₘ.characters W`,
  its admissibility, the operators $T$, the splittings and `FixesGeneric`
  are passed unchanged. Both statements use the same family $R$.
- Endoscopic side: the group is `D.H` with Haar measure `D.ν`, the target
  family $\sigma$ is `D.packet.characters`, and the matching relation is
  `D.matching`. The target Whittaker data are
  $U'_r=(w'_r).U$ and $\chi'_r=(w'_r).\chi$, and `RegularTest` is the
  given one.
- Target pairings: $d_r$ is `(D.labels (w' r)).value`, a function of a
  packet member and an element of the component group `D.T`. The weight
  is `D.stable`. The identity values
  $d_r(b,1)=$ `D.stable b` are `D.degree (w' r)`, since `D.stable b` is
  `D.packet.pairing.value b 1` by definition.
- Target genericity: `D.LowerStrong` at $w'_r$ is
  `SmoothConjecture (w' r) (D.packet.relabel (w' r) (D.labels (w' r)))`.
  This unfolds to `SmoothStrong (w' r).U (w' r).χ D.packet.π (d r)`, the
  `SmoothStrong` hypothesis for the target family at each regular datum.

The closedness, cocompactness, limit-of-compact-subgroups, open-kernel,
`HeredityGeometry`, smoothness, multiplicity-one and Weyl-stability
hypotheses are the same in both statements and are passed through. With
the scalar $c$ in the place of $e$, the given proportionality is the
proportionality of the connected statement. Its conclusion is the
conclusion of `RemovalStatement`: $c=1$, equality of the two
distributions on matching pairs, and a nonzero test on which the operator
distribution is $1$.

## Scope

The parameters $\phi$, $\phi_M$ and the centralizer element $u$ enter
only through the types of the packets. The proof constructs none of the
geometric, splitting, operator or regular-test data. These are hypotheses
of `RemovalStatement`.
