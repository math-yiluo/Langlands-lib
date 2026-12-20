# The regular pinned cell for invertible Weyl order

`Langlands.Endoscopy.Weighted.pinnedCell` proves `PinnedCellStatement`.
Fix a split pinning of an affine group scheme over a field \(k\), with
\(|W|\) invertible in \(k\). Take arbitrary integral scales on the simple
roots whose images in \(k\) are units. The construction in `PinnedRoots`
gives a family of scaled root maps. For **every** such family \(r\), write
\(f\) for its sum of negative tangents. Given a regular Cartan point \(z\)
with vector \(H\), `PinnedOrbit.negative` gives \(v\in U^-(k)\) satisfying
\(\operatorname{Ad}(v)H=H+f\).

It remains to reach \(H'+f\) from \(H+f\) by a unique point of \(U^+(k)\)
when the Cartan coordinates of \(z'\) are obtained from those of \(z\) by
precomposing with `toralAction` for a Weyl element. Here \(H'\) is the
vector of \(z'\).

## Simple reflections on tangent vectors

For a character \(\chi\) and torus tangent \(\xi\), the dual-number value
of \(\chi\) at \(\xi\) has constant term one, by reduction to the identity.
Multiplication of these points therefore adds their epsilon coefficients.
Scaling epsilon and evaluating a cocharacter tangent give the formula
\[
 d\chi(\xi+s\,d\nu(1))=d\chi(\xi)+s\langle\chi,\nu\rangle
\]
in `differential`. In Lean the addition of tangents here is multiplication
in the kernel of reduction.

Suppose \(z'.x=z.x\circ\mathrm{toralAction}(s_\alpha)\) for a simple
reflection. On the linear form for \(\chi\), this replaces \(\chi\) by
\(\chi-\langle\chi,\alpha^\vee\rangle\alpha\). Thus the tangent
\(\xi-t\,d\alpha^\vee(1)\), with \(t=d\alpha(H)\), gives exactly the
character coefficients of \(z'.x\). Uniqueness of the tangent for a split
torus and linearity of the inclusion give
\(H'=H-tC_\alpha\) (`reflected`). The positive transition in
`PinnedReflection` now has the desired target.

## From generators to all Weyl elements

`by_simple` proves the induction principle used in `transition`. If a
property contains the identity and the simple reflections and is closed
under multiplication, the identity
\(s_{s_j(i)}=s_j s_i s_j\) propagates it to every root reflection by
`Base.induction_reflect`. Weyl group induction then gives the property for
the whole group.

Here the property quantifies over both regular Cartan points. For the
identity, equality of coordinates gives equality of tangents. For a product
\(wu\), precompose first by the action of \(w\), then by that of \(u\).
The intermediate coordinates lift to a split torus tangent and are regular
because \(w\) permutes the roots. The two transitions compose by
`InPinnedCell.iff_of_transition`.

## Uniqueness

Suppose \(u,u'\in U^+(k)\) have the same effect on \(H+f\). Then
\[
 q=(uv)^{-1}(u'v)
\]
fixes \(H\). Regularity makes the discriminant a unit. Applying
`GeometricLie.mem_range_of_toralVector_fixed` under the Weyl-order
hypothesis puts \(q\) in the torus, hence in the opposite parabolic
\(P^-(k)\). Since \(v\in U^-(k)\subseteq P^-(k)\), the element
\(u^{-1}u'=v q v^{-1}\) belongs to \(P^-(k)\) as well as to \(U^+(k)\).
The trivial intersection of these subgroups gives \(u=u'\).
