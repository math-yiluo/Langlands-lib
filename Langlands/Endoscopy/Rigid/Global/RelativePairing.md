# Comparison on the relative torus

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, Proposition 4.4.1 uses the relative factor identity for the normalized local factors. This module isolates the torus calculation in that identity, in the orientation of `TransferFactor.Global.RelativeData`. It extends the common-object argument of `Rigid.CommonObjectPairing` to all places by `placePairing_schemeInflation`.

A `PairingInput` consists of a valid torus pair, a rigid cohomology class and a plus character. Its `value` evaluates the pairing before inversion. A `RelativeTarget` specifies a finite subgroup diagram and a quotient map with the middle torus equal to the completion of the given global torus $T$. Validity is required in `RelativePairing`. A `PairingMap` is a morphism of the diagrams for which the source character is pulled back from the target. Its `image` is the pushforward of the source class.

For two inputs $a,b$, a global dual point $\kappa$ and an ordinary local class $x$ of $T$, `RelativePairing` requires maps to a common valid target with a common plus character. Its restriction to the torus must give a local image of $\kappa$ for the specified embedding. The image of $b$ must be the image of $a$ times the inflation of $x$. `PairingMap.image_eq_of_cocycles` proves this last condition if the cocycles have this relation up to a specified coboundary. These hypotheses concern classes and characters and require no equality of pairing values.

If $d$ is a classical value `PairsAt` for $x$ and $\kappa$, `RelativePairing.value_eq` proves
$$
  \operatorname{value}(b)=\operatorname{value}(a)\,d.
$$
Indeed `placeDual_unique` identifies the character in the classical value with the one supplied by the comparison using the surjective cocharacter chart over the algebraic closure. Naturality and multiplicativity on the common target give the quotient as the value on the inflated class. The inflation comparison computes that value as $d$.
