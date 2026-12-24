# Face values of a place in global units

`LocalLieFamily.globalBlock` implements the projection and degree change of
Halleck-Dubé, Definition 16.9 and Remark 16.10 (p. 153), for a single place.
The action of the local finite quotient on the root datum factors through
a homomorphism $f\colon\Delta\to\Gamma$ and the global action $\sigma$.
The natural number $d$ represents the residue degree. The class measures
and densities are those of `LocalLieFamily.localBlock`, with arbitrary class
coefficients. The change uses `InvariantCut.decompositionRestriction` on
the heights. The local integral model, global Levi directions and invariant
real frame are hypotheses of the face calculations.

`globalBlock_of_unit` treats a toral representative with unit root values
outside $M$. The local heights are constant on the support, and this
property persists under projection. The bottom face gives the local mass
and all other faces give zero by `globalFaceValue_of_unit`.

For the transverse situation of Lemma 16.22 (pp. 163–164), let $i$ be
the exceptional root. Write $v_\Delta$ and $v_\Gamma$ for its coroot
projected to the respective fixed Levi spaces. Let $z$ be the local value
for the smallest local Levi containing $i$. Then `globalRootValue` is
$$d\,(z/\lVert v_\Delta\rVert)\,\lVert v_\Gamma\rVert.$$
`globalBlock_of_transverse` uses the local segment calculation, the
nonzero coroot on the local relative line, and the compatibility of coroot
projection. `globalFaceValue_of_transverse` applies the resulting segment
formula. The bottom gives the mass, a relative line whose Levi contains
$i$ gives `globalRootValue`, and all other faces give zero. Both face
calculations apply to any parabolic face with the indicated Levi flat.
Neither calculation assumes that the two fixed spaces coincide.
