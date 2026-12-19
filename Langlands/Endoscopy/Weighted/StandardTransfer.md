# Standard transfer from the ordinary classes

The reduction follows Waldspurger, *Changement de caractéristique et
intégrales orbitales pondérées*, §7.3, p. 1812 and §§8.1–8.7,
pp. 1812–1817. The class sums use the single Lie discriminant factor
and unit lattice test of `LieSumData`, as in Halleck-Dubé, §16,
pp. 149–150. The relative real measures and height conventions in the
ordinary comparisons must agree.

## The common diagram

In `StandardDiagram` the regular parameters initially use the ambient
root system of $G$ with the Levi roots of $M'$ and its action, written
in the ambient lattice. A projection to the ordinary Levi quotient
for $M$ gives the argument of the left hand side. Each node $i$ of
the stable tower has an ambient group with the same Levi $M'$ and
a `ParameterRestriction` from the initial parameter space. Thus all
the arguments of the recursion can be read directly from the initial
parameter. An outer elliptic parameter $s$ selects the node `node s`.

For a realization `X`, `trivial b i` is the trivial-character class sum
at the restricted argument. `stable_eq` subtracts the stable child values
with reciprocal indices as in §8.6 (3). The equation at $b$ is

$$
  J_\kappa(b)
    = I_M \sum_s I_G(s)^{-1} S_{\mathrm{node}(s)}(b).
$$

The intended values of `leviIndex` and `ambientIndex` are the two
fixed dual centre indices of §8.4, p. 1815. The diagram records them as
common positive integers. The tower, restrictions, indices and
`LieUnitFamily` data must be supplied in an application. The structure
alone makes no assertion about their origin in a reductive group.

## Comparison hypotheses and proof

`OrdinaryComparison` asks for the following on integral parameters.

* For matching endoscopic parameters with matching projections, pair
  the ordinary classes, compare their facet terms with common
  centralizer ratios, and identify the two character values on each pair.
* At each node, pair the classes and compare the facet terms of
  matching parameters with the trivial character.

These are ordinary orbital integral and character hypotheses. The
facet normalization is described in `FacetComparison`, with the Haar
conventions of Waldspurger, *Endoscopie et changement de caractéristique*,
Lemma 3.1.1, p. 29 and §3.3, p. 31. A geometric proof of the hypotheses
must specify which ordinary classes correspond and verify their
normalizations.

`Labellings` gathers the regular labelling statements for all the
quotients. Under the common rank and prime bounds,
`OrdinaryComparison.values` applies the projection and restriction
lemmas to obtain the required matches. It reindexes the ordinary
class sums, after cancellation of the Haar factors. Equality of the
functions of trivial sums on the common tower gives equality of their
stable subtractions, including every lower term. `equation_iff`
uses the same outer indices. `integral_iff` uses surjectivity in
both directions, preserving the integral locus by the depth-zero test.

`Supported` requires that a representative with a conjugate in the
lattice have integral parameter. Under this geometric condition the
ordinary and all induced sums vanish outside the integral locus,
since projection and restriction preserve and reflect integrality.
`StableTower.stable_zero` proves vanishing throughout the recursion by
induction on the decreasing dimension. `all_of_integral` thus needs the
support condition only in the target field. It carries the integral
identity in the source field to every regular parameter in the target.
With support in both fields, `all_iff` gives the equivalence over all
regular parameters.
