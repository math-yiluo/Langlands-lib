# Oriented characters on representatives of rational rotation classes

Let $R$ be a real reductive group satisfying `R.IsConnectedRealPoints`. Thus the image of $R$ in the units of the ambient algebra equals its hull, and the identity component of the hull is Zariski dense in the hull. Fix a frame $F$ on a compact Cartan of $R$ and a strongly regular rotation with coordinates $a$ in a marked plane chart of the matching even degree. A `Frame.RotationSection` chooses a Cartan point $L(c)$ for every rational class $c$ of the [rotation datum](ProductRealRotationDatum.md). Its defining condition requires the real rotation image to have the marking assigned to $c$ by `rationalSigns`. The [endpoint comparison](ProductRealRotationClasses.md) identifies this marking with the actual real class.

## Existence and regularity

Under these hypotheses, linearly independent frame forms suffice for existence. For each sign assignment of fixed signature take a marked real rotation and use [existence of Cartan lifts](ProductRealFrameRepresentatives.md). Its marking is preserved by the conjugacy giving the lift. `exists_base` takes the reference coordinates from a given Cartan point and replaces the entry at the identity class by that point, using `rationalSigns_base`. `conjugate_iff` follows from classification by markings and injectivity of `rationalSigns`. With a positive system and preconnected Cartan, every chosen point is regular by the criterion for a rotation lift.

## Two finite sums

Let $f$ be a weight on the [continuous equivalence classes in the oriented family](ProductRealClasses.md). For a dual sign $t$ modulo scalars, `RotationSection.transform` evaluates

$$
\sum_c w_c(t)\sum_\pi f(\pi)\Theta_\pi(L(c)),
$$

where $w_c$ is the [character of the Galois invariant](ProductRealRotationTransform.md) and $\Theta_\pi$ is `classCharacter`. By finite inversion, two transforms on the same section agree precisely when the weighted character sums agree at all its points. This statement allows the values for individual representations to depend on the section.

For a matching orthogonal section and discrete data, with Haar measure, independent frame forms, a positive system and preconnected Cartan, [finiteness of the oriented family](ProductRealWeighted.md) and the signature parametrization allow the two sums to be exchanged. For $f=1$ and an oriented spectral exponent, `transform_one` gives the sum of the allowed sign characters at $t$ times the signed parity alternant divided by the type D denominator at $a$. Indeed the [class sum on each lift](ProductRealRotationValues.md) has that common quotient as its value. This calculation concerns the specified oriented family.
