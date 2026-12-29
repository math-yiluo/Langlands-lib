# Rational lifts of toral reductions of the full fixer

`Langlands.Endoscopy.Weighted.FacetInclusionTorusReduction` proves
`Chart.OriginModel.exists_onTorus_of_fixerReduction`. Let `C` realize
the transport `t` over a local field `F` and let `M` be an origin model
of `C` with split chart `S`. Let `h` be a geometric torus point such that
the full fixer at `v` is contained in `M.integral h`. This means that
conjugation by `C.point h` carries each fixer element into the integral
points of the model.

If `g` belongs to this fixer and `M.fixerReduction h hle g` is a point of
the split chart torus, then some `b` in the same fixer lies on the chart
torus over the separable closure and has exactly the same reduction.
The position can be rational with arbitrary denominators. The proof uses
the containment `hle` for the given `h`. It only invokes `Chart.Shift`
at the origin, with the identity as shift.

## Teichmüller character values

For the tame frame `B`, `B.TeichLift x z` means that `x` is integral in
the separable closure, has residue `z` in the coordinates of `B`, and
satisfies $x^n=1$ for some natural number $n$ that is a unit of the
valuation ring. This definition records the two properties of the
Teichmüller representatives of `TameGrading` used in the proof.

For a nonzero residue, the grading supplies such a lift in the unramified
integers. Its exponent is $q^m-1$ with $q$ the residue cardinality and
$m>0$, so it reduces to $-1$. Two lifts with the same residue agree by
`eq_of_pow_eq_one_of_sub_mem` applied to the product of their exponents.
The product of two lifts is a lift of the product, and Galois translation
preserves the defining properties by `OriginCoords.reduces_galois`.

Write the given reduction as `S.point z`. Lift the value at `z` of each
character in the common character lattice. Uniqueness makes the lifted
values multiplicative in the character, so
`EquivariantCharacterValueDescent.exists_characterValue_eq` realizes them
by a point of the geometric chart torus. The torus clause of the origin
model and separation by characters give an integral section $a$ for
this point with reduction `S.point z`.

## Descent

Fix a Galois automorphism $\sigma$. The torus clause of `Chart.Realizes`
shows that the conjugate point again lies on the chart torus and its
character values are again Teichmüller lifts. It gives another integral
section $a'$ with toral reduction `S.point z'`. The correction
$c=H\,\sigma(H)^{-1}$ for $H$ equal to `C.point h` commutes with this
conjugate because both factors of $c$ lie on that torus. Thus $a'$ is
the image of $a$ under the corrected action $u\mapsto c\,\sigma(u)c^{-1}$
on generic points.

By `exists_fixer_section_corrected`, the original fixer element supplies
an integral section $x$ fixed by that corrected action with the same
reduction as $a$. Now $ax^{-1}$ has trivial reduction and its corrected
image is $a'x^{-1}$. The theorem `reduce_pow_eq_one_of_conj_galois` in
`FacetOriginKernelPower` shows that the reduction of $a'x^{-1}$ is
killed by a power of the residue characteristic. This reduction is the
quotient of the two split torus points. Evaluating each character and
using injectivity of iterated Frobenius shows that $z'=z$. Uniqueness
of the Teichmüller lifts and separation by characters give equality of
the two original geometric torus points. This proves Galois invariance.

Finally `OriginFibre.exists_geometric` gives a rational point. It commutes
with the chart torus and is integral at the origin, so
`OriginFibre.integral_le_fixer` puts it in the origin fixer.
`Chart.OnTorus.fixes` in `FacetInclusionTorus` gives fixation at `v`.
Since conjugation by `C.point h` also fixes this point, the section $a$
computes its reduction by `OriginFibre.reduction_eq_of_section`.

This is a deduction from the origin model, chart and tame grading
properties. Torality of the given reduction is a hypothesis. The proof
does not infer it from any condition on the action on the Lie grades.
