# Measured central motion in Levi coordinates

`MeasuredMotionStatement` supplies the measured part of
`NormFamilyStatement` for the saturation of the matching rows. It works
over a nonarchimedean local field \(F\) of characteristic zero, with
affine group schemes locally of finite type and second countable local
groups. The source group and Levi may be twisted. The target group and
Levi have trivial twist.

## Coordinates and geometric hypotheses

`LeviModel` compares a rational Levi chart with a descent in the
analytic coordinates. Both orbit models intertwine twisted conjugation.
The Levi coordinate map to rational points is continuous. The ambient
coordinate map identifies the radical subgroups and carries the group
inclusion and twisted space inclusion to the corresponding maps in the
rational chart.

Let \(X,Y\) be geometric Levi chambers and \(z,w\) continuous central
homomorphisms from \(F^\times\) on the respective analytic Levi groups.
The corresponding rational points must lie in the scheme centers.
Use the same letters for these rational points. Fix \(t\in F^\times\).
`NormLine` concerns every strong target row parameter \(\delta\) whose
geometric class meets the image of the rational part of \(Y\).
It requires the following data.

* There is a regular geometric Levi point \(p\) in \(X\) with regular
  ambient image and Galois-invariant ambient class. That image is related
  by the norm chart to the projected target parameter.
* There is a rational Levi point \(q\) in the rational part of \(Y\),
  regular in both spaces, with ambient image geometrically conjugate
  to \(\delta\).
* For a polynomial over \(F\) nonvanishing at \(t\), and every
  \(a\in F^\times\) away from its zeros, the ambient images of
  \(z(a/t)p\) and \(w(a/t)q\) are regular. The projected target image is
  strong and is related by the norm chart to the source image.

The norm condition uses the auxiliary projection on the target. The
source point \(p\) need not descend to a rational point.

## Measured conclusion

Assume `FullMeasures` on the source and `TorusMeasures` on the target.
Take the analytic chambers to be the inverse images of the rational
parts of \(X,Y\). For each row with both lists in the corresponding
Levi images, `MeasuredMotion` gives adaptation of its individual
orbits. Locally near \(1\), away from the zeros of a nonzero polynomial,
it gives another row with adapted orbits and bijections on both lists.
Each corresponding pair satisfies `Descent.Along`, including a common
positive compact volume and the discriminant, half modulus and Jacobian
identity. This also applies to an empty source list.

This criterion isolates the geometric and measure comparison for
central translations in Xu, *On the cuspidal support of discrete series
for p-adic quasisplit Sp(N) and SO(N)*, Appendix C, lines 2702–2738
of `1504.08364.tex`. It leaves the geometric hypotheses and the
transfer-factor comparison to be verified for a particular norm datum.
