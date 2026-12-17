# Picard components and the anisotropic open for the universal characteristic

`HitchinPicardStrataStatement` combines the component descriptions in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§5.4.7 and 5.5
(pp. 97–99) with the opening assertion of §6.1 (p. 104). It uses the
individual computations of Proposition 4.10.3 (p. 72) as hypotheses.

## Two bases

Let \(X_0\) be a smooth proper geometrically connected curve over a field
\(k_0\). The finite type scheme \(A_0\) represents sections of the
coefficient space \(C_0\) on this curve. The parameter is evaluation of
the universal section. Work on the open where the section is generically
regular semisimple. Given an integral surjection from the spectrum of an
algebraically closed field to the ground spectrum, form the cartesian
curve \(X\), assumed smooth, projective and geometrically connected. Use
`changeRepresentation` for the scheme of sections after this change of
field. The statement compares the two generically regular bases by an
integral surjection in a pullback square.

The two smooth commutative groups over \(C_0\) are a smooth affine group
with geometrically connected fibres over the regular open and its
relative identity component. On the geometric base both groups and their
inclusion are their prescribed pullbacks. In the Hitchin application they
are the full regular centralizer and the neutral model.

## Geometric inputs

Assume a finite flat surjective toral cover, étale and simply transitive
under the finite étale Weyl group scheme over the regular open. The
splitting data include a finite étale surjection, a Weyl group \(W\) and
a deck group \(D\) acting on it. The order of \(W\) is invertible in the
geometric ground field. The cocharacter lattice of the given root datum
is finite free. Its representation of \(W\rtimes D\) and the subgroup
attached to each dual point are inputs, with coefficients in an
algebraically closed field of characteristic zero. The subgroup in the
application is the Weyl group of the connected dual centralizer.

The full torus chart is given. The geometric formulas `SplitPicardFormulas`
are assumed for every compatible neutral chart. They specify the images
on dual points and the action of modifications on individual torsor
classes. Both rigidified Picard functors on each pointed parameter are
assumed to have smooth group scheme presentations. These hypotheses
separate the computations of Chapter 4 from the relative assertions.

## Conclusions

* The original regular base has a unique open on which the geometric
  point criterion is finiteness of the full Picard component group, in
  the sense of `IsAnisotropicOpen`.
* On the geometric regular base the two component sheaves exist with
  their evaluations on families of torsors. Extension of structure group
  gives an epimorphism from the neutral to the full component sheaf.
* There is a universal cameral normalization. For each mark on the
  geometric curve there are normalization strata on the pointed base
  and labels given by inertia and the stabilizer of the marked component
  of the normalized split cameral curve. `OnPointedChart` requires the
  two cocharacter descriptions, including interpolation, and restriction
  isomorphisms under which the epimorphism commutes with the projections
  from the constant cocharacter sheaf. The quotients use sheafified local
  relations as in `ComponentSheaves`.
* On these same pointed charts the inverse image of the anisotropic open
  consists precisely of the strata for which the stabilizer fixes no
  nonzero cocharacter. The induced stratification has the restricted
  index order.

The criterion uses no assertion about the maximal monodromy pair or the
existence of a smooth cameral curve. The degree bound used for the
irreducibility and maximality results in §§5.3.2 and 5.4.8 is therefore
absent here.
