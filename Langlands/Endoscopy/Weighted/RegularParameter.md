# Rational regular parameters in a Levi quotient

Halleck–Dubé [§16.1, pp. 149 and 152](https://arxiv.org/pdf/2611.26750v1#page=149)
uses the image in the Levi characteristic space of a generically regular parameter
for an endoscopic Levi. [Theorem 17.9, p. 174](https://arxiv.org/pdf/2611.26750v1#page=174)
also uses integral parameters with regular generic point. This module describes
these parameter conditions in toral coordinates.

An `UnramifiedQuotient F Γ` gives a surjective homomorphism $π$ from the absolute
Galois group of the local field $F$ to a finite group, with open kernel containing
inertia. Take an action $ρ$ on the ambient root datum through $Γ$ and a set $S$
of Levi roots. For an endoscopic subsystem the action can be twisted by Weyl
elements. A `RegularParameter π ρ S` is a [Levi Weyl orbit](ToralOrbit.md) of
linear maps $X$ from the character lattice to a separable closure. We require
ambient [regularity](RegularOrbit.md), meaning nonvanishing on all ambient roots
for a representative. We also require that every representative stay in the
orbit under

$$
  X \longmapsto σ \circ X \circ ρ(π(σ))^{-1}
$$

for every absolute Galois element $σ$. This uses the geometric Weyl quotient
before taking Galois fixed points, so a representative need not be rational.

`RegularParameter.Integral` requires nonnegative valuation on every character
coordinate for one representative. `integral_iff` proves that any prescribed
representative gives the same test, since a Weyl transformation permutes the
lattice. This expresses the integral condition in the finite toral quotient.
Indeed, integral values give integral evaluations on integral invariant
polynomials. In the converse direction, each coordinate is integral over the
invariants by the monic polynomial formed from its Weyl translates. One can
make this test after passing to the unramified splitting field. The module uses
these coordinates directly and does not construct a comparison of schemes.
`IntegralRegularParameter` imposes this condition without requiring any root
value to be a unit.

For a representative defined over the [framed tame field](TameGrading.md),
`integral_iff_inPiece` identifies this condition with membership of its tame
orbit in the depth-zero piece. The proof compares the grading's rational
valuation with the real valuation after the inclusion into the separable
closure. It then uses the Weyl action to move the depth bound between
representatives of the tame orbit. Existence of a tame representative is a
separate question.

`ParameterProjectionStatement` concerns the change from $S'$ to $S$ with
$S'\subseteq S$. Suppose $ρ$ preserves $S$ and each $ρ'(γ)ρ(γ)^{-1}$ acts on
characters through the Weyl group of $S$. The statement asks for a unique map
on the regular rational parameters taking the orbit of every $X$ to its orbit
under the larger subgroup (`IsParameterProjection`). It also asks that any such
map detect integrality in both directions. This isolates the change of Levi
quotient in Theorem 16.6 from the endoscopic character and measure choices.
