# Artin comparison from its three geometric inputs

## Statement

`ArtinComparisonGeometricInputsStatement` is the conjunction of three
propositions of the Library.

1. `ArtinElementaryFibrationNeighborhoodStatement` (module
   `Langlands.Cohomology.ArtinComparison.ElementaryFibration`). Let \(n\) be a
   natural number, \(X\) an affine scheme over \(\mathbf C\) that is smooth of
   relative dimension \(n + 1\), and \(x\) a complex point of \(X\). Then there
   are a Zariski open \(U\) of \(X\) containing the image of \(x\), an affine
   scheme \(S\) over \(\mathbf C\) that is smooth of relative dimension \(n\),
   and a morphism \(f : U \to S\) over \(\mathbf C\) satisfying
   `HasRelativeCurveCompactification`. That is, there are an open immersion
   \(j : U \to P\), a closed immersion \(i : D \to P\) whose image is the
   complement of the image of \(j\), and a morphism \(p : P \to S\) with
   \(f = p \circ j\), such that \(p\) is smooth of relative dimension one,
   proper and geometrically irreducible, and \(p \circ i\) is finite, étale
   and surjective.
2. `ArtinElementaryFibrationRowsStatement` (module
   `Langlands.Cohomology.ArtinComparison.ConstantEffacementInduction`). Let
   \(S\) and \(X\) be locally of finite type over \(\mathbf C\), with \(S\)
   smooth and affine, and let \(f : X \to S\) be a morphism over
   \(\mathbf C\) satisfying `HasRelativeCurveCompactification`. Let \(R\) be a
   commutative ring, \(M\) an \(R\)-module with finite underlying set and
   \(C\) the constant sheaf \(M\) on \(X(\mathbf C)\). Then the right derived
   functors in degrees \(\ge 2\) of the ordinary direct image along
   \(f(\mathbf C)\) vanish at \(C\). Moreover the homology sheaves in degrees
   \(0\) and \(1\) of `ordinaryDirectImageResolution` (the direct image of the
   chosen injective resolution of \(C\)) satisfy
   `HasAffineEtaleLocalTrivializations`: on the complex points of a pointed
   affine étale refinement of any pointed étale object of \(S\), they become
   isomorphic to the constant sheaf of a module with finite underlying set.
3. `AffineRiemannExistenceStatement` (module
   `Langlands.Cohomology.ArtinComparison.ConstantEffacementDegreeOne`). For
   every smooth affine scheme \(X\) over \(\mathbf C\) and every surjective
   covering map \(\pi : T \to X(\mathbf C)\) with finite fibres, there are an
   étale \(X\)-scheme \(U\) with finite structure map and a homeomorphism
   \(e : U(\mathbf C) \cong T\) such that \(\pi \circ e\) is the map
   \(U(\mathbf C) \to X(\mathbf C)\) given by `classicalSiteMap`.

These are the geometric facts used in SGA 4, Tome 3, Exposé XI. The first is
the step to which the proof of Proposition 3.3 (printed p. 69, PDF p. 72)
reduces: a rational point \(x\) of a smooth irreducible scheme of dimension
\(n\) over an algebraically closed field has a neighbourhood \(U\) with an
elementary fibration \(U \to V\) onto a smooth \(V\) of dimension \(n - 1\).
Elementary fibrations are defined in Définition 3.1 (printed pp. 68–69, PDF
pp. 71–72). The Lean data ask for a proper rather than projective
compactification, and also ask the base to be affine, which follows by
shrinking the base. The second is the computation in the proof of Lemme 4.5
(printed pp. 75–76, PDF pp. 78–79). There \(R^0 f_{cl*}\) is the constant
sheaf, \(R^1 f_{cl*}\) is a locally constant torsion sheaf, and
\(R^q f_{cl*}\) vanishes for \(q > 1\). In the induction step on printed
p. 76 (PDF p. 79), Théorème 4.4(i) (printed p. 74, PDF p. 77) lets such
locally constant sheaves with finite fibres be treated as étale sheaves,
which become constant étale locally. The third is the essential surjectivity
part of Théorème 4.3(iii) (printed p. 73, PDF p. 76) for smooth affine
schemes and surjective coverings. This file states the conjunction and does
not prove it.

## Result

`artinCohomologyComparison_of_geometricInputs` proves
`ArtinCohomologyComparisonStatement` from
`ArtinComparisonGeometricInputsStatement`. That target statement (module
`Langlands.Cohomology.ArtinComparison.Statement`) asks, for every smooth
quasi-compact scheme \(X\) over \(\mathbf C\), every commutative ring \(R\)
and every degree \(i\), for a natural isomorphism, on finite locally constant
étale module sheaves \(F\), between the étale cohomology
\(H^i(X_{et}, F)\) and the ordinary cohomology of the inverse image of \(F\)
on \(X(\mathbf C)\). This is Théorème 4.4(iii) of the same Exposé (printed
pp. 74–75, PDF pp. 77–78).

## Proof

The proof composes reductions proved in the Library, following the proof of
Théorème 4.4 (printed p. 75, PDF p. 78): (iii) follows from (ii) and the Leray
spectral sequence for the comparison morphism.

1. `artinConstantLocalEffacementDegreeOne_of_affineRiemannExistence` turns the
   third input into `ArtinConstantLocalEffacementDegreeOneStatement`, the
   degree-one case of local effacement for finite constant coefficients.
2. `artinConstantLocalEffacement_of_elementaryFibrations` combines it with the
   first two inputs into `ArtinConstantLocalEffacementStatement`, local
   effacement in every positive degree, by induction on the relative
   dimension as in Lemme 4.5.
3. `artinEtaleLocalEffacement_of_constant` passes to finite locally constant
   étale coefficients (`ArtinEtaleLocalEffacementStatement`), and
   `artinComparisonHigherDirectImage_of_effacement` gives the vanishing of the
   positive-degree direct images (`ArtinComparisonHigherDirectImageStatement`),
   Théorème 4.4(ii).
4. `artinComparisonUnit` proves `ArtinComparisonUnitStatement`, the degree-zero
   input, without any of the three hypotheses.
   `artinCohomologyComparison_of_unit_and_acyclic` then gives the target.
