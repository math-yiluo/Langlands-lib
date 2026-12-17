# The neutral kernel over a finite field

`Langlands.GroupScheme.GaloisPoint.neutralPoint` proves
[`NeutralPointStatement`](NeutralPoints.md). Let \(G\) be a commutative group
scheme locally of finite type over a finite field \(k\), and write \(H=G^0\).
Let \(i:H(\bar k)\to G(\bar k)\) be `neutralInclusion` and \(c\) the
projection modulo its image. Write \(s\) and \(\sigma\) for geometric
Frobenius on the points of \(H\) and \(G\), respectively.

## Finiteness and smoothness

`Langlands.GroupScheme.quasiCompact_of_locallyOfFiniteType_connected`
works for any connected group scheme locally of finite type over a field.
Choose an affine open neighbourhood \(U\) of the identity. By
[`ConnectedFieldOpenProduct.surjective`](../ConnectedFieldOpenProduct.md),
multiplication maps \(U\times_k U\) onto the group. The source has compact
underlying space, so its continuous image is compact. This gives
quasi-compactness over the field. The argument adapts
[`quasiCompact_of_smooth_connected`](../SmoothFieldComponent.md) by using
the product theorem for groups locally of finite type.

The [identity component](../FiniteTypeIdentityComponent.md) is connected
and locally of finite type. Thus the preceding argument makes \(H\) of
finite type. The [finite-field point theorem](../../AlgebraicGeometry/PointTopology/FiniteFieldProof.md)
applied to \(H\) gives finiteness of \(H(k)\) and of the fixed set of
\(s^n\) for every \(n>0\). Applied to \(G\), its local finite type clause
gives open stabilizers on all of \(G(\bar k)\). The coefficient action on
`RingPoint` is the action on `affinePoints` by precomposition. Passing to
additive notation in `twistModule` preserves these stabilizers, so
`isSmoothRep_iff_isOpen_stabilizer` gives smoothness of the representation.

## Torsion and the Lang map

The inclusion of \(H\) is an open immersion, hence a monomorphism. This
makes \(i\) injective and gives commutativity of \(H\) by
`isCommMonObj_of_mono`. Naturality of coefficient change gives
\(\sigma i=i s\). By `QuotientGroup.eq_one_iff`, every \(x\in\ker c\) is
\(i(a)\) for some \(a\in H(\bar k)\).

The point theorem gives a positive \(n\) with \(s^n(a)=a\). In
`torsion_of_period`, the map \(y\mapsto y^m\) commutes with \(s\), hence
with \(s^n\). All nonnegative powers of \(a\) therefore lie in the finite
fixed set of \(s^n\). By `finite_powers`, \(a\) has finite order and so
does \(i(a)\).

Apply [`commutativeLang`](CommutativeLangProof.md) to \(H\) to write
\(a=b\,s(b)^{-1}\). Then \(h=i(b)\) lies in \(\ker c\) and satisfies
\[
 h\,\sigma(h)^{-1}=i\bigl(b\,s(b)^{-1}\bigr)=x.
\]

## The fixed kernel

The map in `fixed_equiv` sends \(y\in H(k)\) to \(i(\bar y)\), where
\(\bar y\) denotes coefficient extension. This lies in the fixed kernel
by `conjugate_extend` and equivariance. Conversely, if \(x=i(a)\) is
fixed, then \(i(s(a))=i(a)\), so \(s(a)=a\). The descent clause of the
point theorem gives a unique \(y\in H(k)\) extending to \(a\). Thus
extension followed by inclusion gives the required bijection, and the
fixed kernel has order \(\lvert H(k)\rvert\).
