# Orbital equivalence of restricted tensor tests

`Langlands.Endoscopy.Global.OrbitalFamily` packages the local `Tests` of
[SimultaneousTransfer](../SimultaneousTransfer.md) and one reference test
per place. All orbital forms use their local Haar coordinates. Taking
stable orbital forms gives the stable version of the construction.

This is an internal algebraic construction for the passage between the
finite products of Arthur, *A stable trace formula I. General expansions*,
§4, pp. 61–62 (4.2)–(4.4) and pp. 64–65 (4.9), and a restricted tensor
product of tests. The retained source is `arthur-stable-trace-formula-I`,
SHA-256 `16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`.
The direct limit argument below derives from the Library's
[restricted tensor product](../../Representation/RestrictedTensor/Basic.md).
It applies to arbitrary local orbital families. The choice of actual local
group, integral, hyperspecial unit and transfer factor is separate.

For a finite set $V$, `At V` is the algebraic tensor of the tests and
`AtQ V` the tensor of the local quotients by the joint kernels of their
orbital forms. `classAt V` tensors the quotient projections. It is
surjective by lifting factors of elementary tensors and then lifting
linear combinations. The linear form `orbitalAt V j` has elementary value

$$
  O_j(\otimes_{v\in V} f_v)=\prod_{v\in V} O_{v,j_v}(f_v).
$$

By `classAt_eq_iff` two finite tensors have equal images precisely when
all these products, extended linearly, agree. Indeed, the orbital forms
factor through the local quotient maps. There they separate by
`orbitalQuotient`, so `FiniteTensor.productFunctional_separates` detects
the difference of the two images, without a dimension bound.

`Test E` and `Q E` are the actual algebraic direct limits over $V\supseteq E$,
with maps `includeAt` and `includeAtQ`. Transition adjoins `unit` and its
class `unitQ` respectively. Reference entries inside $E$ are immaterial.
The restricted tensor projection `classOf E` is surjective by
`map_surjective_of_surjective`. It commutes with the finite projections
by the component formula for restricted tensor maps on elementary tensors
and linearity (`classOf_includeAt`).

`Equivalent` asks for representatives at some common finite stage whose
product evaluations agree. The theorem `classOf_eq_iff` identifies this
relation with equality under `classOf E`, giving a quotient model for the
orbital classes. Indeed equality in the target limit gives a common
stage of equality of the two projected representatives. Extension by
reference tests commutes with projection by the elementary tensor
formula. Finite separation then applies. Conversely project the two
representatives at the given common stage and include their equal images
in the limit. This argument needs no nonvanishing assumption on the
reference classes. Recovering equality back at an earlier stage from the
limit requires injectivity of the corresponding inclusion.
