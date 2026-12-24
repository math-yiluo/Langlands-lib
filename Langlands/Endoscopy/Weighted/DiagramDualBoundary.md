# The dual boundary equations for transported Weil lifts

For the comparison of Mœglin–Waldspurger I.6.3(13), take a placement
with the powers of `DiagramPinnedArgument` and the two lifts of a
`WeilTorus`. The hypotheses record the following separate data.

* `DualInput` expresses the common parameter point by twisted conjugation
  and its cochain by the quotient of two normalizers times the common
  dual inversion product.
* `WeilTransport` maps both normalizers and torus coordinates to those of
  the Weil lifts. It respects the actions, projection and twisting, maps
  the origin and identifies the numerical rows. The image of the common
  conjugator differs from the conjugator of the lifts by left multiplication
  by a single torus element $t$.
* `WeilExpansion` gives the torus terms of both lifts by `weilCochain` with
  a common family of character values. These restrict on the support to
  the specified induced Weil parameters. The multiplicity and asymmetric
  sign conventions are those of `DiagramWeilProduct`.

Write $v=t\,\mathrm{weilShift}$. By `Words.point_change` the parameter
point equals the image of the common point times $d(t)$. The shift is
killed by $d$, giving `dual₁` with $d(v)$. Transporting the common word
formula gives the normalizer quotient before changing the conjugator.
`weil_quotient` cancels the symmetric terms except for the supported
parameter product. `map_weil_product` combines the remaining signs with
the correction off the support. Finally `Words.corrected` gives `dual₀`,
identifying the corrected cochain with the image of the common cochain
times $v^{-1}w(v)$. These equations supply the dual conditions of
`DiagramSignedModel` under the indicated hypotheses.
