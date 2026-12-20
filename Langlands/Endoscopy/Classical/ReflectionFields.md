# Root fields in the classical normalization

`Splitting.fields` constructs the two lists in
`CoTempered.MainDiagram.InversionFields` from the inversions of the GL
block reversal. Use the splitting field $K$ of the diagram action, with
its self-dual measure for the trace character. For a unitary group this
is $E$. For a nonsplit even orthogonal group it is the discriminant
extension. The input `Splitting` imposes degree two in these cases. In
the split cases its field entry is unused and may be the base field.

The equivalence of `ReflectionRoots` enumerates the inversions in a fixed
order on transverse roots. `enumerate_nodup` and `mem_enumerate` prove
that every inversion occurs exactly once. For each inversion the list
entries are determined by the diagram of its rank-one group.

| Diagram | SL list | SU list | Contribution |
| --- | --- | --- | --- |
| Fixed | $F$ | | $\lambda(F/F)$ |
| Exchanged | $K$ | | $\lambda(K/F)$ |
| Linked | | $(F,K)$ | $\lambda(K/F)^2\lambda(F/F)^{-1}$ |

Only odd unitary groups give linked diagrams. The base entry transports
the original measure along the identity trace. Induction along the
identity and equality of the two conditional constants then show
$\lambda(F/F)=1$ in `fieldLambda_base`.

Induction on the list recovers the product of the rank-one factors.
`weylLambda_fields` identifies the actual `MainDiagram.weylLambda` with
`weyl` and `weylLambda_count` evaluates it using `exponent`. In particular
the quadratic exponent is $k$ in nonsplit type D and
$kN_0+k(k-1)/2$ or $kN_0+k(k+1)/2$ for even or odd unitary groups,
respectively. It vanishes in the split cases. `fields_refine` gives
equality of the lists themselves, including their order and measures,
when internal positive roots are added or removed.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.7 pp. 25–26 and A.5 pp. 147–148. The common enumeration is an
internal choice making the root products in the diagram of §6.5.1
comparable without reordering.
