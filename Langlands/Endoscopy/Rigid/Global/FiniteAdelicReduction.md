# Comparing the two finite adelic images

`finiteAdelicComparison_of_local` derives `FiniteAdelicComparisonStatement`
from `FiniteLocalComparisonStatement` and `AdelicLevel.DetectionStatement`.
The argument is the comparison immediately before Lemma 3.5.3 in
T. Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations* (2018), `kaletha-global-rigid-inner-forms-2018`,
§3.5, proof of Proposition 3.5.2 (PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`).

Take a normalized continuous representative $c$ of the distinguished
finite class. Let $x$ be the family of local factor sets obtained by
choosing sections of the canonical extensions. At each place $v$,
`AdelicLevel.localEmbed` transports a finite band point along the chosen
embedding of algebraic closures and includes it into $T_i(\overline{F_v})$.
It is equivariant for the decomposition homomorphism. Two identities
identify the specializations of the degree-two cochains.

* For the principal image, `localA_ofGlobal` follows by evaluating a
  pure tensor $a\otimes 1$ at the chosen place.
* For the image of the Shapiro cocycle, `localA_ofShapiro` uses
  `AdelicShapiro.restrictBand_cocycle` to recover the localized factor
  set. Evaluation on the characters $\mathrm{present}(y)$ of the band
  gives the identity on points of the first torus.

The finite local comparison hypothesis supplies a continuous one-cochain
$b$ that compares the restricted $c$ and the projected localization of
$x_v$. `LocalChange.ofBandComparison` uses $(\mathrm{localEmbed}\circ b,1)$.
The first local change equation follows by applying `localEmbed` to the
comparison. Both degree-one cochains are trivial and the isogeny kills
the embedded band, giving the second equation. This provides a local
change for every place, so degree-two detection gives the desired
equality of classes at the finite index. Neither arithmetic hypothesis
is proved here.
