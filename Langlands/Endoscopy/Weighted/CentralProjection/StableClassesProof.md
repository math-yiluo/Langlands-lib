# Descent and rational orbit representatives

`stableClasses` proves the three assertions of
[`StableClassesStatement`](StableClasses.md) for every `StableModel`.
They supply the rational classes, centralizers and loci used in the
comparison of the trivial-datum functions \(r\) in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §5.7, pp. 157–158. The
proof uses only the actions and the two fixed-point identifications.

## Representatives

Take a rational point \(a\) of the geometric orbit of \(x\), and its
class \(c\) in `RationalClasses`. The `class_repr` identity of
`LieClassPoints` gives a fixed Levi element \(r\) carrying the point of
\(a\) to the chosen representative of \(c\). The compatibility `act` of
the two identifications then shows that \(a\) is the translate of
`point c` by the inverse of the rational image of \(r\), an element of
\(M\). Conversely a rational translate of a representative stays in the
geometric orbit by the same compatibility. Finally, if an element of
\(M\) carries `point c` to `point d`, its preimage in the fixed group
relates the two representatives. The two classes are therefore equal in
the quotient defining `RationalClasses`, and `class_repr` gives
\(c=d\).

## Stabilizers

Let a rational ambient element \(g\) fix a representative, and let \(b\)
be the image in \(D\) of its geometric Levi transporter. By `actAmbient`
and `actLevi` the conjugate \(b^{-1}\,\mathrm{ambient}(g)\,b\) fixes the
initial point, hence lies in the image of the geometric Levi by
`centralizer`. Conjugating back preserves this image because \(b\) lies
in it. The hypothesis `mem` then places \(g\) in \(M\).

## Loci under the geometric injection

Injectivity of \(f\) on rational points follows from injectivity of the
geometric map and its compatibility `rational` with \(f\). Equivariance
and the base points carry the second geometric orbit into the first, so
\(f\) maps the second locus into the first. Conversely factor a
geometric transporter of the first orbit as an element acting trivially
times an image from the second Levi. Applying that second element to the
second base point gives a geometric preimage of the given rational
point. Every Galois translate of this preimage has the same image, so
injectivity makes it rational. The fixed-point identification of the
second model supplies the required rational point of the second locus.
