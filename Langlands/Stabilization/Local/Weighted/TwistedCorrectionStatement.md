# Regularity of the twisted comparison

`TwistedCorrectionRegularity` states the calculation of the quotient
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.9, pp. 209–211, formula (3) and the proof of (4). It isolates
the regularity argument from the subsequent limit of weighted integrals.

Let $T,U$ be the scaled and ordinary centralizer roots in a common
Euclidean space, and let $a$ represent the split centre of the twisted
Levi. Use $R$ to index the ambient chambers. Write $r,r_0$ for the
respective families, $c$ for their quotient, and $c_1$ for the quotient
formed with constant bases $|d(\chi(\alpha))|_F$, where $d$ sums the
ordinary absolute values of rational coordinates.

* The identity $r=c r_0$ holds pointwise. The exponential convention
  keeps all factors nonzero even for Lean's totalized logarithm. Only
  general-position values near the identity enter the germ assertion.
* If every coefficient lies on its root line, all four products satisfy
  `IsFamily`. In the adjacent chamber condition, any factor that changes
  sides has restriction on the wall normal's line. Its exponent vanishes
  on the wall. This argument uses the ray test in `centralizerPositive`.
* Suppose the coordinates $\chi$ are nonzero on nonzero restrictions
  and respect positive rational scaling there. Assume for each ray
  through $\beta\in T\cup U$ that
  $$\sum_{\gamma\in T\cap\mathbb Q_{>0}\beta}\rho(\gamma)
    =\sum_{\gamma\in U\cap\mathbb Q_{>0}\beta}\tau(\gamma).$$
  This is the input from II.1.8(8), before projection to $a$.
  Then the filter at one off the finitely many rational walls is
  nontrivial, and on that filter $c(t)=c_1$ eventually, simultaneously
  for every chamber and every spectral parameter.

The last conclusion gives an explicit nonarchimedean form of regularity.
On a ray with nonzero restriction the normalized character
$\chi(\alpha)/d(\chi(\alpha))$ is constant. Applying the scaling
identity in `RationalCharacterLaws` leaves a common base whose exponents
agree by the displayed equality after projection. The quotient retains
only the factors with the constant bases.
