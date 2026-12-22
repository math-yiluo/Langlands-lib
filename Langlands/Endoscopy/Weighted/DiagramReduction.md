# Reduction of the relative constant

In the comparison of Waldspurger §5.4 (5) and (6), the absolute
normalization contributes a relative constant on a fixed torus.
`ReductionPairing` supplies pairings on two enlarged complexes, with
naturality for the maps forgetting the extra point coordinates,
including into the full complex, and projecting to the induced tori.
The induced pairing here is the specific one given by local reciprocity
and the chosen root characters in `DiagramInducedPairing`.

Use a diagram coroot system, signed root map and dual cocharacters,
with odd multiplicities on the contributing symmetric orbits. Assume
the signed denominator conditions, the semisimple root values on the
point representative, local constancy on the Galois side and the
continuity convention on the Weil side. For cycles $y,z$ write
$y',z'$ for `reducedPoint` and `reducedParameter`. In $y'$ the first
cochain is multiplied by the inversion product on the residual lifts.
In $z'$ it is divided by the positive product on the induced parameter.
Each cochain also has the corresponding quotient section defect, and
the extra point coordinates are one. The two cycle lemmas use the
fixed geometric lift and `parameter_defect`, respectively.

`ReductionPairing.separate` applies `Coordinates.separate` with those
same lifts. It gives the factorization

$$
 Q(y,z) = N(\operatorname{diag}(\ell),f)\, B(y',z')
$$

for the induced parameter $f$ and residual lifts $\ell$. With trivial
asymmetric characters, `WeilLift.pair_lift` evaluates the first factor
as the leading product times the type 3 correction of Waldspurger's
Errata §2. Thus `inverse_pair` cancels this whole factor. For a locally
constant pinned representative $t$, `relativeConstant` specializes to
the relative cycle built from $t$ and the inverse Lie splitting cocycle,
and to the Weil representative of the matching torus. The result is

$$
  \operatorname{relativeConstant}=B(y',z')^{-1}.
$$

This identity uses the three stated naturality hypotheses. Comparing
the residual pairing for different tori requires further information.
