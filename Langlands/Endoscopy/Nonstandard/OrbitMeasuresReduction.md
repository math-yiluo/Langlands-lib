# Orbit measures from the exponential chart and quotient measures

The module `Langlands.Endoscopy.Nonstandard.OrbitMeasuresReduction` states two
propositions. It proves neither of them.

## `ReductiveDescentStatement`

For fields `F`, `K` in one universe with `K` an algebraic closure of `F`
(`IsAlgClosure F K`), and a group scheme `G` over `Spec F`: if the base change
`G_K` along `algebraBaseMap F K` is connected reductive (`IsConnectedReductive`),
then `G` is connected reductive.

Recall that `IsConnectedReductive G` asks that `G` be smooth, affine and connected
over `F`, and that the base change of `G` to `AlgebraicClosure F` have trivial
unipotent radical (`HasTrivialUnipotentRadical`). The statement is the standard
fact that these properties descend from an algebraic closure:

- smoothness and affineness descend along the faithfully flat and quasi-compact
  base change `Spec K → Spec F`;
- `G_K → G` is surjective, so `G` is connected when `G_K` is;
- `K` and `AlgebraicClosure F` are both algebraic closures of `F`, hence
  `F`-isomorphic. The base change of `G_K` to `AlgebraicClosure K` is therefore an
  extension of `G` over `AlgebraicClosure F` to a bigger algebraically closed field.
  For an extension `K'/k` of algebraically closed fields and a linear algebraic
  group `H` over `k`, the unipotent radical satisfies `R_u(H)_{K'} = R_u(H_{K'})`
  (Conrad, *Reductive group schemes*, remark after Definition 3.1.1, p. 81, proved
  in Exercise 3.4.1, p. 104). So triviality of the unipotent radical passes
  between the two geometric base changes.

The `GaloisPinningData` of a `DiagramPinned F K` records connected reductivity
only for the base change to `K`. With this statement, the group itself over `F` is
connected reductive.

## `OrbitMeasuresReductionStatement`

```
LieKernel.ToralRepsStatement → LieKernel.CartanExponentialExistsStatement.{0} →
  ReductiveDescentStatement.{0} → OrbitMeasuresExistStatement
```

`OrbitMeasuresExistStatement` (module `Langlands.Endoscopy.Nonstandard.TripleFamilies`)
asks, at every rational point `Y` of a regular stable toral class
`stableToralClass A.pin X`, for orbit measures (`OrbitMeasures dg Y`). These consist of
a Haar measure `dV` on the rational centralizer `centralizerLie A Y`, a left and
right Haar measure `dt` on the stabilizer of `Y` in the rational points, related to
`dV` through the exponential on small neighborhoods of `0` (`ExponentialMeasures`),
and a quotient measure `dq` compatible with the ambient Haar measure `dg`
(`QuotientIntegration.IsCompatible`). It also asks for such measures with every
prescribed `dV`.

The three premises supply these as follows.

- `LieKernel.ToralRepsStatement` makes every rational point of a regular stable
  toral class regular (`LieKernel.Regular`, that is `RationalLie.RegularTorus`): its
  stabilizer is the group of rational points of a maximal torus, and in particular
  it is commutative.
- `LieKernel.CartanExponentialExistsStatement` gives, for each Haar measure on the
  regular centralizer `LieKernel.Cartan G Y` (the same submodule as
  `centralizerLie A Y`), a unique Haar measure on `LieKernel.torus G Y` (the
  stabilizer) satisfying `LieKernel.CartanExponential`, and conversely. Its
  defining formula is that of `ExponentialMeasures`.
- `ReductiveDescentStatement` makes `A.group` connected reductive. The Library
  theorem `Weighted.RationalLie.quotient_exists` then gives the compatible
  quotient measure. Connected reductivity is used there to make the ambient
  rational points unimodular (`Weighted.RationalLie.haar_right`).

The torus measure is right-invariant because the stabilizer is commutative.

## Sources

- J.-L. Waldspurger, *L'endoscopie tordue n'est pas si tordue, intégrales
  orbitales* (manuscript, 2006), §3.10, p. 39: the Haar measures on the centralizers correspond to
  Haar measures on their Lie algebras through the exponential near `0`, and they
  determine the quotient measures on the orbits.
- B. Conrad, *Reductive group schemes*, in *Autour des schémas en groupes*,
  Panoramas et Synthèses 42–43 (2014), Definition 3.1.1 and the remark after it,
  p. 81, and Exercise 3.4.1, p. 104: reductivity is checked on a single geometric
  point, because unipotent radicals commute with extension of algebraically closed
  fields.
