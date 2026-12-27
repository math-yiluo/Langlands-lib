# Regular torus centralizers under the derived cover

The passage to a simply connected derived group in Waldspurger, *À propos
du lemme fondamental pondéré tordu*, §§4.3–4.4, uses regular Lie representatives
on the cover.
This module derives the regularity needed when the image of a representative
differs by a central translation from a given regular vector. It uses the
Library's `RegularTorus`, which requires a nonzero discriminant and a maximal
torus representing the full centralizer.

Let `H → D → G` be the simply connected cover of the derived subgroup followed
by its inclusion. Over any algebra over the characteristic zero ground field,
the exponent of the finite kernel kills any tangent vector in the kernel of
the first differential. That exponent is a unit in the algebra. The second
map is a monomorphism, giving `injective_coeff` for the composite. On each
affine test of a scheme point, naturality of the conjugation action and this
injectivity identify the two centralizing conditions. Thus `centralizer_comap`
computes the whole subgroup functor on `H`.

`torusChoice` uses the given maximal torus and these same two maps in the
construction of the algebraic fundamental group. The maximal torus theorem
for the resulting intersection and the formula for the range of the first
projection give `toral_preimage`.

In `regular_lift` the integral cover reduction realizes a central difference
in the Lie algebra of the center. Such a vector has full centralizer, so
`central_mul` cancels it in the centralizer test. The preceding preimage
calculation now applies. The left inverse and central remainder of the
cover projection give the discriminant equality via `CentralProjection.lieFactors`.
Finally `regular_translate` combines invariance of the discriminant under
rational conjugation with transport of the maximal torus by the inner
automorphism.
