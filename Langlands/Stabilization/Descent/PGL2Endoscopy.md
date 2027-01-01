# Why no smaller elliptic term occurs

`PGL2EndoscopyStatement` is a specialization of the definitions used by
Mœglin–Waldspurger, vol. 1, I.1.5 and vol. 2, VI.5.1–5 (pp. 692–697),
VII.1.9–10 (pp. 767–769). It uses the global datum of `Endoscopy.Data` and
`Triplet` from `GeometricCoefficients`. The hypotheses describe the dual
coordinates. The assertion does not construct a global setting.

For the ambient group, `SplitDual` prescribes the full direct product of the
standard determinant-one group in degree two with the Weil group, with trivial
twist and character. The additional `WeilModel` supplies the arithmetic
realization of the Weil group and its maps at the finite places.
`GlobalEndoscopicDatum` requires local cohomology agreement. The centre is
$\{\pm I\}$ with trivial action, so its cocycle gives a continuous sign
character trivial on each local Weil group. Embedding the signs into
$\mathbb C^\times$ gives the one-coordinate trivial permutation action in
`Ordinary.Local.PermutationWeilDetectionStatement`. Detection at the finite
places forces the character to be one. The equality of the cocycle with one is
part of the conclusion.

Consequently every lifted Weil element of the datum commutes with $s$. If $s$
is noncentral, its two eigenlines are distinct by semisimplicity. In this basis
its centralizer in $\mathrm{SL}_2(\mathbb C)$ is the connected determinant-one
diagonal torus. All the lifts have matrix part in that same torus. Its entire
connected centre is then fixed, which violates `EndoscopicDatum.IsElliptic`.
A central $s$ has full connected centralizer. For the torus case `TorusDual`
requires only commutativity of the dual and the untwisted trivial-character
conventions. Every $s$ then has full connected centralizer, irrespective of
its cocycle.

Hence in each case the relevant elliptic data have the full dual. For a
quasi-split inner occurrence, `Input.Included` excludes this possibility from
the proper sum in VII.1.10. The principal term is treated separately there.
