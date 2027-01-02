# Proof of the rational multiplicity formula

`lieHasse` proves [LieHasseStatement](LieHasse.md).

Let $Y$ be the rational Lie vector chosen for the class $c$ above $a$.
First change the base of the geometric orbit from $X$ to $Y$.
`classVector_covers` gives a rationally conjugate representative for each
class in either parametrization. Composing the corresponding rational
conjugators and using `classVector_unique` shows that the two changes of
base are inverse. Rational conjugators extend to adelic ones. Hence the
fibre above $a$ identifies with the classes based at $Y$ whose vectors
are adelically conjugate to $Y$.

Use `lieBoundary` at $Y$ and restrict the resulting equivalence to this
subtype. The formula for the chosen class transporter and `adelicBoundary`
identify the additional predicate with triviality over the geometric
adeles. Interchanging this predicate with neutrality of the image in
$H^1(k,G)$ gives `ShaOne.Relative i`.

Since $G$ is connected reductive and $T$ is a torus, the smoothness,
affineness and connectedness conditions for `ShaOne.relativeHasseEquiv`
hold. Composition gives the bijection with the torsor kernel. This
last kernel is a subset of the finite set of locally trivial torsor
classes for $T$ by `HasseFinite.finite_torus_hasseKernel`.
