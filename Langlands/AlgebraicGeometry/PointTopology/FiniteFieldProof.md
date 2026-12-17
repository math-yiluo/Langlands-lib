# Frobenius descent, periods and finiteness of scheme points

`Langlands.AlgebraicGeometry.PointTopology.finiteFieldPoint` proves
[`FiniteFieldPointStatement`](FiniteField.md). Write \(q=|k|\) and let
\(\sigma\) be geometric Frobenius on \(\bar k\), the inverse of the
\(q\)-power map. Its action \(\tau\) on \(X(\bar k)\) precomposes a point
with \(\operatorname{Spec}(\sigma)\).

## Descent of the given point

For any scheme \(X\) over \(k\), `exists_affineOpenPoint` factors a
geometric point \(x\) through an affine open \(U\). Write
\(f\colon \Gamma(U,\mathcal O_U)\to\bar k\) for the corresponding
\(k\)-algebra map. The inclusion of the open induces an injection on
points and commutes with coefficient change by associativity.
By `affineSchemePointEquiv_changeRing`, applying a coefficient
automorphism \(\gamma\) replaces \(f\) by \(\gamma\circ f\). Thus
`fixed_open_iff` tests whether \(\gamma\) fixes \(x\) by testing whether
it fixes every \(f(a)\).

When \(\tau x=x\), each \(z=f(a)\) satisfies \(z^q=z\) by
`FiniteField.geometricFrobenius_eq_iff`. The criterion
`FiniteField.pow_card_eq_self_iff_mem_range` puts every such \(z\) in
the image of \(\iota\colon k\hookrightarrow\bar k\). Restricting the
codomain of \(f\) to that image and applying the inverse of the isomorphism
from \(k\) gives a map \(g\) with \(\iota\circ g=f\). The associated
point of \(U(k)\) therefore maps to a point of \(X(k)\) whose extension
is exactly \(x\).

The map \(\operatorname{Spec}(\bar k)\to\operatorname{Spec}(k)\) is
flat and surjective by faithful flatness, hence an epimorphism by
`Flat.epi_of_flat_of_surjective`. Cancelling it proves injectivity of
extension on all of \(X(k)\), giving uniqueness. Conversely,
\(\sigma\circ\iota=\iota\), so every extended rational point is fixed.
This proves `fixed_iff_unique_lift` without a finite type assumption.

## Open stabilizers and a positive period

Assume \(X\) is locally of finite type over \(k\). The same holds for
\(U\), so `affineCoordinate_finiteType` supplies a finitely generated
coordinate algebra. For a finite set \(s\) of generators, put
\(E=k(f(a)\mid a\in s)\) inside \(\bar k\). The extension is finite
because these finitely many values are algebraic. Fixing them is equivalent
to fixing \(E\) pointwise. It also suffices for \(\gamma\circ f=f\) by
`AlgHom.ext_of_adjoin_eq_top`. Thus `stabilizer_eq_fixingSubgroup`
identifies the full stabilizer of \(x\) with the fixing subgroup of \(E\),
which is open in the Krull topology.

Let \(d=[E:k]>0\). Since \(|E|=q^d\), each \(z\in E\) satisfies
\(z^{q^d}=z\). By `geometricFrobenius_pow_apply_eq_iff`, this says that
\(\sigma^d\) fixes \(E\) pointwise. Induction using `ringTestMap_comp`
shows that the action of \(\sigma^d\) is the iterate \(\tau^d\), giving
\(\tau^d x=x\).

## Finiteness for a finite type scheme

Assume also that the structure morphism is quasi-compact.
`ringPointEquiv` identifies the rational points with the type in
`Scheme.Hom.finite_fieldPoints` for the extension \(k/k\).

For \(n\geq 0\), apply
`AlgebraicGeometry.ProEtale.CondensedRing.finite_frobeniusFixedPoints_of_pow_eq_refl`
to the identity automorphism of \(X\), whose first power is the identity.
Send a point fixed by \(\tau^{n+1}\) to its underlying scheme morphism.
`Over.w` gives the base equation. With identity twist, the other equation
says that precomposition by the \((n+1)\)-st power of
`geometricFrobeniusField k` leaves that morphism unchanged. This follows
from `iterate_coefficientEquiv` and `geometricFrobeniusField_hom_pow`.
The map into this finite type of fixed points is injective by
`RingPoint.ext`. No separatedness assumption is needed.
