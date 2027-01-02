# Simple connectedness of finite products and separable Weil restrictions

Both results follow from the central-isogeny criterion in
[`IsSimplyConnected`](Basic.md). The product argument works over any field.

## A section of every central isogeny

Let \(P=\prod_i H_i\) be a finite product of simply connected semisimple
field groups. The theorem `IsSemisimple.pi` gives semisimplicity of \(P\).
For `IsSimplyConnected.pi` it remains to invert an arbitrary central
isogeny \(q:C\to P\) with \(C\) semisimple.

By [`SimplyConnectedHomLift.liftHom`](HomLift.md), each coordinate
inclusion \(\iota_i:H_i\to P\) lifts to a homomorphism \(a_i:H_i\to C\).
Here \(C\) is connected reductive and \(P\) is separated by affineness.
The inclusions of distinct factors commute on every test scheme. So do
the lifts, by [`commute_of_finiteKernel`](../CentralIsogeny/CommutingLifts.md).
Indeed their commutator factors through the finite kernel of \(q\), and a
pointed morphism from a smooth connected affine group into a finite group
scheme is constant.

[`CommutingFamily.multiplication`](../CommutingFamilyMultiplication.md)
therefore gives a homomorphism \(s:P\to C\) restricting to \(a_i\) on
each factor. Since \(q\circ s\) restricts to \(\iota_i\) on every factor,
`pi_hom_ext_of_factorInclusion` gives \(q\circ s=1_P\). Now \(s\circ q\)
and \(1_C\) agree after composition with \(q\). The uniqueness of lifts
from the connected reductive group \(C\), expressed by
`IsCentralIsogeny.cancel_of_connectedReductive`, gives \(s\circ q=1_C\).

## Restriction of scalars

Let \(K/k\) be finite separable and \(H\) an affine, locally finite type,
simply connected semisimple group over \(K\). Over an algebraic closure
\(\Omega\) of \(k\), [`AffineWeil.embeddingProductIso`](../AffineWeilEmbeddingProduct.md)
identifies the base change of \(\operatorname{Res}_{K/k} H\) with
\[
\prod_{\tau:K\hookrightarrow_k\Omega} H\times_{K,\tau}\Omega.
\]
For each \(\tau\), use that embedding for the \(K\)-algebra structure on
\(\Omega\). Then `isSimplyConnectedFieldExtension` applies to precisely
that factor. The product result gives simple connectedness over \(\Omega\),
and [`IsSimplyConnected.of_algebraicExtension`](AlgebraicExtensionReflection.md)
reflects it to \(k\). This proves `AffineWeil.isSimplyConnected`.
