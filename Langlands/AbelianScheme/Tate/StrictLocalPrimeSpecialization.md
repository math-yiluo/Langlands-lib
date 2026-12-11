# Equivariant specialization on the rational prime Tate module

Let \(q:T\to S\) be a morphism from the spectrum of a strictly henselian
local ring. Let \(A\) be an abelian scheme over \(S\) and let \(p\) be a
prime invertible on \(S\). The path between the finite étale fibre
functors at two field-valued points \(s,t\) of \(T\) is obtained by
extending a lift to \(T\) and restricting at the other point.
`PrimeAdic.rationalStrictLocalSpecialization` applies rational Tate
transport to this path. At each finite level the underlying transport
is the one on the \(p^n\)-torsion cover.

Suppose an endomorphism of \(T\) over \(S\) commutes with automorphisms
of the two field points. These automorphisms give loops acting by
precomposition in the fibre functors. `pathConjugation_strictLocalPath`
identifies the two loops by conjugation, using equivariance of the path
and cancelling the path against its inverse. Conjugation preserves
integer powers, so the monodromy transport formula proves
`PrimeAdic.rationalStrictLocalSpecialization_monodromy` for every integer
power, including the inverse actions.
