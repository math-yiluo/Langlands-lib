# The ordinary parameter chart in a geometric frame

`parameterCoordinates` proves `ParameterCoordinatesStatement`. The frame and
twisted inner form are arbitrary. The construction uses the geometric origin
of the chart, so it does not require a rational origin. The source conventions
are those of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue* (2016), vol. 1, I.1.2, p. 4 and vol. 2, VII.1.1–2, pp. 749, 751–752.

## Presentation

Write π for `conorm` and Z for `centre A`. The restriction of π to Z kills
`differences A` by `conorm_one_iff`. It therefore gives a homomorphism on
`Origin A`. Multiplying its value by π(t) defines the presentation, which is
surjective already with origin [1]. Given equal images of (t,[a]) and
(t′,[b]), take z = a/b. Then t′/(tz) lies in the kernel of π and hence equals
s/θ(s) for some torus point s. Also [b] is the translate of [a] by z⁻¹.
Conversely, the factor s/θ(s) dies under π and the two factors z and z⁻¹
cancel. This gives exactly the contracted product relation.

## Translated actions

Galois acts on Z and preserves its subgroup of differences because the twist
commutes with Galois. Lift each `D.z σ` to Z. The defect of these lifts is a
central difference by `TwistedInnerForm.defect_eq`, applied with a lift of
the central defect of `D.u`. Injectivity of the torus inclusion verifies the
equation in torus coordinates. Thus the classes of the lifts form a cocycle
on the quotient of Z. Inverse translation by this cocycle gives the origin
action. The same construction with `centralTwist_cocycle` gives the base
action. On a representative [a] the new origin has coordinate
z(σ)⁻¹σ(a), so the two actions agree under the presentation.

`Carries.galois_conj` restricts conjugation by the linear Galois action to
the Weyl subgroup. Each Weyl element fixes `centralTwist` by
`Carries.centralTwist`, which gives compatibility with inverse translation.

## Centralizers

Use `parameterRoots` from `ParameterRootsProof` for finiteness, existence of the reflection
operators, triviality of norm characters on central points and the signed
generation formula for `localWeyl`. Define the subgroup at m by pulling the
closure of `signedReflections m` back to the Weyl subgroup. This agrees with
`localWeyl` on every representative. In the presentation π(ta) the central
factor a disappears from the norm tests. The active indices are exactly those
with norm −1 in type 3 and norm 1 otherwise. The formula `Reflects` determines
the operator on every point, so the selected reflections give precisely the
signed set under the inclusion. `MonoidHom.map_closure` and injectivity of
the inclusion transport generation to the Weyl subgroup.

For transport by w, take representatives of m and w(m). `MW.Frame.lift`
supplies a normalizer element carrying the first twisted point to the second.
`MW.Neutral.conjugation` identifies their connected centralizers, and
`MW.Frame.Identifies.conj_local` transports their Weyl elements. This works
on the whole geometric target.
