# Local orbital interpolation with prescribed support

In the proof of Lemma 7.3, Arthur, *A stable trace formula III*, §7,
pp. 108–109, prescribes orbital values inside a stable conjugacy class
at two auxiliary places. `LocalOrbitalInterpolationStatement` gives
the ordinary orbital part of this construction on one component.

Use `LocalTestData` at a finite place of a number field, with trivial
central subgroup as in the reduced case of §7. Assume the component's
point group is Hausdorff, locally compact and totally disconnected.
Fix `LocalTestData.Measures` with convergent orbital integrals on the
test space. For finitely many strongly regular representatives $x_a$
on that component, pairwise nonconjugate over the completion, take any
open set $U$ containing them and any complex numbers $b_a$.

There exists a test $f$ vanishing off $U$ and on the other components
such that
$$
|D(x_a)|^{1/2}
\int_{G_{x_a}\backslash G} f(g^{-1}x_a g)\,d\dot g=b_a
$$
for every $a$. Here $G$ is the component point group and the formula
uses `Measures.normalized` with the full centralizer quotient and
the chosen compatible measures. Closedness of the rational orbits is
unnecessary. The assertion concerns ordinary values on the ambient
group. Identification of Levi classes with ambient classes, transfer
factors and constraints involving stable orbital integrals are separate
issues in the application.
