# Normalization data on the quotient measures

For a homomorphism $j:H\to G$, subgroups $T\subset G$, $S\subset H$,
a point $a\in G$ and Borel measures $\nu,\nu'$ on $T\backslash G$ and
$S\backslash H$, `NormalizedHaar` asserts existence of
`HaarNormalizationData`. The data collect the inputs of
`NormalizedProductStatement` except for the stabilizer identification.
They include the following assumptions.

* The ambient, central and covering groups have smooth reductions, a
  residue isogeny and formally étale product fiber coordinates. The
  integral subgroups have Haar mass one. The central factor maps into
  $a^{-1}Ta$ and the product map is continuous.
* There are measured exponential charts for the central group and $S$,
  and a chart for $T$ compatible with the conjugated product and carrying
  the product Lie measure. The topological, countability and measure
  hypotheses are those of `NormalizedProductStatement`.
* $T$ and $S$ are closed. Their Haar measures are regular and right
  invariant, and $\nu,\nu'$ are compatible with the corresponding
  ambient and stabilizer measures under quotient integration.

`NormalizedHaarStatement` says that if $S$ is the stabilizer of $Ta$
under $j$, these data give `Nonempty (MatchedHaar j T S a ν ν')`.
Thus the class sum can use the normalizations of Waldspurger §4.4 without
a separate assumption comparing the two volume ratios. This is a derived
application of the local product formula. Existence of the models and
charts is still a hypothesis on each pair of quotient measures.

## Sources

* J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
  `waldspurger-2009-twisted-weighted-fl`, SHA-256
  `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
  §§2.4 and 4.4, pp. 124 and 144–146.
* J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales
  orbitales*, `waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256
  `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`,
  §3.10, pp. 39–40.
