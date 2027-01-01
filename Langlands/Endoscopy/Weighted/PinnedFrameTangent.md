# From the geometric Jordan product to a rational Lie parameter

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3,
p. 151 constructs the comparison of Lie coordinates through a sequence
of torus isogenies. The barred regular parameter enters the proposition
of §5.4 on p. 152. Here the tangent vector is computed in the actual
frame of a group argument. A central cocycle may occur in the descent
of the torsion factor.

Let the field be nonarchimedean local of characteristic zero. Take a
Jordan decomposition, a frame logarithm `A`, and a placement `V` of
the frame torus in the pinned endoscopic connected centralizer.

* `tangent` evaluates the differentials of the pinned characters on the
  logarithm. The product rule at the identity proves additivity.
* `scalar` assumes the Waldspurger group bound for the endoscopic group
  of the reference diagram. It restricts the bound to the frame torus,
  extends the rational exponential graph to the separable closure and
  maps it into the group. `diagramToralExp` supplies a scalar function
  with value one at zero and the required character evaluations. The
  torus inclusion is injective, so the torus point recovered this way
  is the given exponential. Multiplying by the geometric torsion value
  gives the product identity for every character.
* For Lie diagram data, `RegularTangent` records the derived and central
  coordinates, a splitting, and regularity on the source, the barred
  group and the ambient diagram for every value of the last center.
  `OrbitMatch.exists_regularTangent` assumes the orbit comparison of
  `PinnedFrameMatch`, a lift of the original action, the signed tangent
  support formula, ambient regularity and the same group bound.
  Bijectivity of toral evaluation and the first decomposition give the
  coordinates. The center theorem supplies a splitting. The two signed
  tests and `scalar` then give all three regularity conclusions by
  `diagramAmbientRegular`.

For any such `RegularTangent`, `member` uses the conjugation of tori
in `V` to place the rational image of the logarithm in the indicated
stable class. Assuming the derived cover of the barred endoscopic group
is quasi-split, `parameter` applies `diagramLieParameter` to this member.
The resulting unique parameter consists of a nonempty barred stable
class and a rational ambient central element. Its class and central
coordinate agree with the chosen splitting. The realization assertion
holds for each diagram isogeny, including the rational decompositions
and the nonstandard toral transport in `DiagramLieData.Realizes`.
