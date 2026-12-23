# Evaluation of adjoint coordinates on rational and first-order points

Let `ι : H ⟶ G` be a homomorphism over a field `k`, with `G` affine. Fix natural
finite coordinates `c : Lie.FiniteCoordinates G d` for the tangent module and a
vector `Y` in `Lie(G)(k)`. Over any test algebra, extend `Y` by scalars, act by
the adjoint action of the image under `ι` of a test point of `H`, and read
coordinate `i` using `c`. The two lemmas in `GradedNilpotent.Expansion` compute
this operation for the evaluations used in `AdjointUnipotentExpansionStatement`.

* `eval_rational` takes a rational section `u` of `H`. Naturality of `c`
  shows that extending `Y` along the identity of `k` leaves it unchanged.
  `AffineWeil.sectionsCoeffEquiv_target` identifies the image of the coefficient
  point of `u` with the coefficient point of `rationalPoints.map ι u`. The
  resulting coordinate is therefore that of `rationalPoints.map ι u • Y`
  by the definition of `RationalLie.rationalAdjoint`.
* `eval_tangent` assumes also that `H` is affine and `G` is locally of finite
  type. A tangent vector `z` at the identity of `H` is a point over `k[ε]`
  reducing to the identity. Its composite with `ι` is the point representing
  `Lie.targetMapLinear ι k z`. By `Lie.equiv_adjoint_constant`, the coefficient
  of `ε` in coordinate `i` of the conjugated constant vector is coordinate `i`
  of the adjoint differential applied to `Y`. The underlying linear map of
  `Lie.adjointDifferentialLieHom` is this differential. Thus
  `Lie.adjointDifferentialLieHom_apply_bracket` identifies the result with
  coordinate `i` of `⁅Lie.targetMapLinear ι k z, Y⁆`. The conjugating vector
  occurs on the left of the bracket.

These are internal consequences of the cited coordinate and tangent identities.
They do not require a cocharacter or smoothness. The infinitesimal computation
uses the actual dual-number point, so it also holds over a finite field and
when the differential of `ι` has a kernel. In particular, a vector in that
kernel gives zero infinitesimal coefficient.
