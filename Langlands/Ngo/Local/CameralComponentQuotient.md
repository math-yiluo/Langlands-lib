# The full Picard component quotient on loop classes

`Langlands.Ngo.Local.CameralComponentQuotientStatement` packages the
quotient needed for comparing the local Picard groups of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§3.9.1–6, pp. 49–52.

Let \(G\) be a smooth affine commutative group over the geometric disc
and \(v\) a group homomorphism from geometric loops to a group \(Λ\).
`HasLoopComponentQuotient` says that \(v\) is surjective and that a
finite-type presentation of the Grassmannian gives a geometric topology
with separately continuous multiplication on the Picard group. It
requires a surjective homomorphism \(q:Λ\to\pi_0(P_G)\) with finite
kernel equal to the specified set. The value \(q(v(x))\) must be the
component of the Picard point represented by the loop \(x\).

The first assertion deduces this conclusion from the geometric
component sequence `HasPicardComponentSequence`, with kernel the
classes of integral sections. The second uses `HasPicardDualSequence`
with its fixed Weil coordinates and component class map. In this case
\(Λ\) is the cocharacter coinvariant group and the kernel consists
precisely of classes killed by the auxiliary cocharacter inclusion on
coinvariants. Both assertions concern the component group for the full
model after passing from its relative identity component.
