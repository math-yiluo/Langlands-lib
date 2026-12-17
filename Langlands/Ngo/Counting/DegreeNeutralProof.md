# Lang surjectivity and the neutral point count in every degree

`Langlands.Ngo.Counting.degreeNeutral` proves
[`DegreeNeutralStatement`](DegreeNeutral.md). Let \(G\) be a commutative group
scheme locally of finite type over a finite field \(k\) of order \(q\). Write
\(H=G^0\), let \(c\) be the projection of \(G(\bar k)\) onto its quotient by the image of
\(H(\bar k)\), and let \(\sigma\) denote geometric Frobenius on \(G(\bar k)\).
We keep this quotient and this geometric point group throughout.

## Comparing geometric points

Fix a finite extension \(E/k\) of degree \(n\) and a \(k\)-embedding
\(j:E\to\bar k\). Giving \(\bar k\) its \(E\)-algebra structure through \(j\)
makes it an algebraic closure of \(E\). In `extendEmbedding`, uniqueness of
algebraic closures up to isomorphism gives an isomorphism
\(e:\bar E\to\bar k\) extending \(j\).

Write \(F_E,F_k\) for the geometric Frobenius automorphisms of the two
coefficient fields. The identity \(\#E=q^n\) gives
\[
 F_k^n(e(x))=F_k^n\bigl(e(F_E(x))^{q^n}\bigr)=e(F_E(x)).
\]
The first equality uses `FiniteField.geometricFrobenius_pow_card`. The second
moves the power through the automorphism and uses
`geometricFrobenius_pow_apply_pow_card_pow`. This proves `intertwine`.
Induction in `frobenius_pow` identifies powers on points with change of
coefficients by powers on the field.

For \(J=H_E\), `comparePoints` is the multiplicative equivalence
\[
 t:J(\bar E)\xrightarrow{\sim}H(\bar E)\xrightarrow{e_*}H(\bar k).
\]
The first arrow is [`Lie.affineBaseChangeEquiv`](../../GroupScheme/Lie/BaseChange.md).
Only the test schemes need to be affine. Naturality of this arrow gives both
compatibilities used in the proof. By `compare_frobenius`, \(t\) carries
geometric Frobenius \(s\) on \(J(\bar E)\) to the \(n\)-th power on
\(H(\bar k)\). By `compare_extend`, if \(r:J(E)\simeq H(E)\) is the same
base change comparison over \(E\), then
\(t(\bar y)=j_*(r(y))\) for every \(y\in J(E)\), where \(\bar y\) denotes
extension to \(\bar E\).

## Lang and descent on the kernel

In `overExtension`, the [identity component](../../GroupScheme/FiniteTypeIdentityComponent.md)
is geometrically connected and locally of finite type. It is quasi-compact by
[`neutralPoint`](../../GroupScheme/FiniteFieldTorsorPoint/NeutralPointsProof.md).
Its inclusion is a monomorphism, so \(H\) is commutative and the inclusion
\(u:H(\bar k)\to G(\bar k)\) is injective. Thus \(J\) is a connected
commutative group scheme of finite type over \(E\). The composite \(i=u\circ t\)
is injective with image \(\ker c\), and naturality of \(u\) gives
\(\sigma^n i=i s\).

The lemmas `transferGroup` and `transfer` apply the degree-one theorems over
\(E\). For \(x=i(a)\), [`commutativeLang`](../../GroupScheme/FiniteFieldTorsorPoint/CommutativeLangProof.md)
gives \(a=b\,s(b)^{-1}\). Taking \(h=i(b)\) gives
\(x=h\,(\sigma^n h)^{-1}\) with \(h\in\ker c\).

Every \(i(\bar y)\) for \(y\in J(E)\) is fixed by \(\sigma^n\).
Conversely, if \(i(a)\) is fixed then injectivity of \(i\) gives \(s(a)=a\).
By [`finiteFieldPoint`](../../AlgebraicGeometry/PointTopology/FiniteFieldProof.md),
there is a unique \(y\in J(E)\) with \(\bar y=a\), and \(J(E)\) is finite.
This proves bijectivity and finiteness of the fixed kernel. Precomposing the
bijection with \(r^{-1}\) gives exactly the map
\[
 H(E)\longrightarrow \operatorname{FixedKernel}(c,\sigma^n),
 \qquad z\longmapsto u(j_* z).
\]

Finally, for every \(n>0\), `FiniteField.finrank_galoisExtension` supplies
an extension of degree \(n\). Applying `overExtension` there gives Lang
surjectivity and finiteness independently of any supplied field. Applying it
to each given \(E,j\) gives the stated bijection for that embedding.
