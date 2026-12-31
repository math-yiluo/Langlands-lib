# Imaginary twists of rational tempered pairs

`TemperedOmega.imaginaryTwist e τ ν` realizes the distribution `τ.traceAt e ν`
by a tempered pair on the original vector space. The construction comes from
`Spectral.imaginaryTrace` in `HeightCutoff` with the height coordinates used
by `TemperedOmega.traceAt`. It supplies the inducing representation at a
variable imaginary parameter.

## Stability under unitary twists

`TemperedConstituents.twist` treats a unitary character $\chi$ with open
kernel. Start with an embedding into the twisted representation and an
irreducible quotient of the embedded representation. Twist both maps by
$\chi^{-1}$, using `twist_inv_twist` to identify the target of the embedding
with the original representation. The linear maps stay injective and
surjective, respectively, and the quotient stays irreducible by
`isIrreducible_twist_iff`. The original constituent hypothesis now supplies
analytic temperedness. `isTemperedModCenter_unitaryTwist` twists the quotient
back, preserving temperedness for the same Haar measure on the central
quotient.

`TemperedOmega.unitaryTwist` also assumes $\chi\circ\theta=\chi$ for the
source automorphism $\theta$. This equality lets the same origin operator
intertwine the twisted actions with the original source character.
`InvariantPositiveForm.twist` retains the original inner product, so the
origin operator still preserves it. Admissibility and finite length follow
from `SmoothRep.isAdmissible_twist_iff` and `finiteLength_twist_iff`.

## Height character

Use `Spectral.heightCharacter` on the linear part of `heightCoordinates`.
Local constancy of the height gives an open kernel, the complex exponential
has norm one, and `Weighted.twistedHeight_auto` gives invariance under the
source automorphism. Thus `imaginaryTwist_apply` gives the action
$$
  g\longmapsto \operatorname{phase}(e(H(g)),\nu)\,\pi(g)
$$
for the twisted height $H$. The representation remains irreducible if the
original one was. The height origin is zero, so the phase on the origin
operator in `Spectral.imaginaryTrace` is one. This proves
`trace_imaginaryTwist` directly from the two trace definitions.
