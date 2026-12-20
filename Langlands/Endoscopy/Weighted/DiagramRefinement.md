# The matched coefficient in the refined sum

This is the coefficient comparison from (5) to (6) in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §5.4, pp. 154–155,
for a fixed [matching chart](DiagramTorusMatch.md) and compatible
transport and character data. `groupFactor` uses the
[absolute coefficient](StableFactor.md) of the shifted group point
with the prescribed pinning transported to the rational orbit.
It is zero off the rational part of the geometric orbit. The absolute
formula is Mœglin–Waldspurger I.6.3(13), omitting the discriminant.

Let $k$ specify an initial orbit and a refinement. Put
$a=\mathtt{scOrbitTransporter}(k)$. The theorem `refinement` gives

$$
  \Delta(\delta,e_{k_1}\eta)\,\omega(j(a))
  = \kappa\, \Delta_{\rm Lie}(a^{-1}\cdot\operatorname{pr}(X_{k_1})).
$$

The point on the right is exactly `scOrbitPoint` of the same index
used in [the refinement of integrals](SimplyConnectedOrbits.md).
This follows the order in Waldspurger, *L'endoscopie tordue n'est pas si
tordue*, §3.11, p. 42. `OrbitExpansion.refinement` accounts for the
ambient character and the common shift. Its character diagram also
supplies the restriction to the stabilizer. `lieOrbit_scalar` then
computes the base ratio and the two extension values are one by coset
membership. The remaining $\kappa$ is [the relative constant](DiagramRelative.md),
including the type 3 correction. In particular it has no refinement
index. Independence of the choices of chart and pinnings would require
a comparison between those choices.

`normalized` proves this equality with $\kappa=1$ under the integral
relative product and reciprocity hypotheses of `relativeConstant_one`.
The unramified characters are tame since a principal unit has norm one.
The assumptions include unit root parameters, a shift of order prime
to the residue characteristic, odd residue characteristic and the
prime-to-residue-characteristic condition on the twist period. The
theorem does not assert the existence of these data for every torus.
