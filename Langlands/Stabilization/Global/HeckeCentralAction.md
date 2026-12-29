# Central characters of contributing representations

`HeckeCentralActionStatement` supplies the central character condition in
[HeckeTransferred](HeckeTransferred.md) for the classes of Arthur,
*The Endoscopic Classification of Representations*, §3.3, pp. 137–139.
The argument is an internal deduction from the test module description of
the spectrum and the realization by forms. It concerns the entire centre of
the adelic group. The choice of the positive central subgroup for the test
space is a separate matter.

## Scalar action and continuity

For each index of the adelic spectrum there is a unique continuous character
of the centre acting by scalars on the whole representation. This part also
applies at indices whose coefficient is zero.

For a central element \(z\), pairing with continuous linear functionals
shows that \(\pi(z)\) commutes with each integrated test operator. At least
one of those operators has nonzero image because their images span the
simple test module `π.core`. Its range is finite dimensional and invariant
under \(\pi(z)\). A complex eigenvector in this range is thus a nonzero
vector of the core. Its eigenspace in the core is invariant under the free
algebra of tests, by induction on the algebra element. Simplicity and then
density give the scalar equation on the full space.

Evaluating on one nonzero vector proves uniqueness and multiplicativity
of the scalar. Choose a continuous linear functional nonzero on that
vector. The ratio of its value on the translate to its value on the vector
gives a continuous function of \(z\). The inverse scalar comes from
\(z^{-1}\), proving continuity into \(\mathbb C^\times\).

## Descent from forms

Let \(O\) be the chosen automorphic model. For every nonzero coefficient
assume `Realized π O`. This takes a subquotient and a `CoreMap` as in
[HeckeConstituent](HeckeConstituent.md) and requires that the map intertwine
the infinite components of rational central translations on the numerator.
Equivariance under the finite components is already part of `CoreMap`.
Supplying this realization belongs to the automorphic representation
and trace formula inputs.

Every rational central element acts trivially on the functions by right
translation, since it can be moved to the left. Lift a core vector to the
numerator, translate first by the finite component, which preserves that
subspace, and then by the infinite component. The two equivariance equations
give trivial action on the core. Its nonzero vector then forces the central
character to be trivial on rational central elements.

If the ramification set is contained in `X.V` and every transfer row has
target spectrum `X.U`, this gives `HeckeTransferred.Alignment X B d`
and the `FromForms` hypotheses for all nonzero coefficients. No identity
of transferred distributions is used.
