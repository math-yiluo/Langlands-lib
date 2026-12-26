# Proof of the comparison of twisted Weil classes

`LeviComparison.compare_classes` proves `LeviComparison.Statement`
of the module `Langlands.Stabilization.Local.LeviComparison`, the lemma
on pp. 1251–1252 of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.9. As in that module, write \(T\) for the
complex torus `DualTorus D` of characters of the cocharacter lattice
`D.Y`, \(Z_G\) for `dualCentre D` and \(Z_M\) for `leviCentre D S`. The
finite group \(\Gamma\) acts on \(T\) through \(\sigma\), and the norm
of \(t\in T\) is `FixedNorm.product σ t`, the product of the
\(\sigma(g)t\) over \(g\in\Gamma\).

## Connected fixed components

`component_eq` rewrites `component`, the image of the identity
component of the fixed subgroup, as the connected component of \(1\)
within the fixed set. Both centres are annihilators of integral spans of
coroots: \(Z_G\) by `dualCentre_eq_latticeAnnihilator`, and \(Z_M\), for
the coroots indexed by \(S\), by `levi_annihilator`. `FixedNorm.norm_image`
therefore describes each connected fixed component, in \(T/Z_G\)
(`full_norm`) and in \(T/Z_M\) (`levi_norm`), as the image of the norm.
Hence projection carries the component for \(G\) into, and in fact
onto, that for \(M\); `component_down` records the inclusion.

The key point is `fixed_kernel`: a point of \(T/Z_G\) fixed by
\(\Gamma\) with trivial image in \(T/Z_M\) lies in the connected fixed
component. Represent it by \(c\in Z_M\). By `simple_test`, a point of
\(T\) lies in \(Z_G\) exactly when it is trivial on all simple coroots.
Each \(\sigma(g)c\) differs from \(c\) by an element of \(Z_G\), so it
has the same evaluations as \(c\) on the simple coroots. Choose a
\(|\Gamma|\)-th root \(r(z)\) of each complex unit \(z\) (`root`), with
\(r(1)=1\). By `prescribe` there is \(t\in T\) whose value on each
simple coroot \(\alpha^\vee\) is \(r(c(\alpha^\vee))\): the simple
coroots form a basis of the coroot lattice, and the character so
defined on that lattice extends to `D.Y` by
`Topology.exists_complex_character_extension`. Since \(r(1)=1\) and
\(S\) consists of simple indices, \(t\in Z_M\). The coordinate condition
in `LeviAction`, applied to \(t\) and to \(c\), then shows that every
\(\sigma(g)t\) takes the value \(r(c(\alpha^\vee))\) on each simple
coroot \(\alpha^\vee\). Hence the norm of \(t\) takes the value
\(r(c(\alpha^\vee))^{|\Gamma|}=c(\alpha^\vee)\) there, so it represents
the given point modulo \(Z_G\), and `full_norm` places that point in the
component.

`component_up` combines these facts: a fixed point \(v\) of \(T/Z_G\)
whose projection lies in the component for \(M\) lies in the component
for \(G\). By `levi_norm` the projection is the image of the norm of
some \(t\). The image \(u\) of the same norm in \(T/Z_G\) lies in the
component for \(G\) by `full_norm`, and `fixed_kernel` applies to
\(v/u\).

## Injectivity

If two pairs are equivalent for \(G\), through a cochain \(a\) and a
point \(c\) of the connected fixed component, their projections are
equivalent for \(M\) through \(a\) and the projection of \(c\), by
`component_down` (`respects`). So `project` induces a map \(j\) on
`Classes` by `Quotient.map`, and \(j\) sends the class of \(x\) to the
class of `project x` by definition.

Conversely (`reflects`), suppose that the projections of \(x\) and
\(y\) are equivalent for \(M\) through \(a\) and \(c\). Apply \(a\) to
\(x\): the second coordinate becomes \(b=x_b\,d(a)\), and the first
coordinate becomes that of \(y\). The compatibility conditions of the
two pairs then show that \(y_b/b\) is fixed by every \(\sigma(q(w))\),
and hence by \(\Gamma\), as \(q\) is surjective. Its projection is
\(c\), so `component_up` places \(y_b/b\) in the component for \(G\),
and \(x\) and \(y\) are equivalent for \(G\) through \(a\) and
\(y_b/b\). Hence \(j\) is injective.

## Lifting over a central cocycle

Let \(t\) be the lift in `Over` of the second coordinate of the Levi
pair \(y\) with first coordinate \(u\). Since the values of \(a\) lie in
\(Z_G\), its equation shows that \((1-\theta)u(w)\,t\) and
\(\sigma(q(w))t\) have the same image in \(T/Z_G\). This is precisely
the compatibility condition for the pair \(x\) with first coordinate
\(u\) and second coordinate \(tZ_G\). Its projection is \(y\), as the
two pairs agree coordinatewise (`eq_of_coords`), and the pair \(x\), the
point \(t\) and the cocycle \(a\), with the equation of `Over`, witness
`CentralImage.Image` for the class of \(x\) and the class of \(a\).
