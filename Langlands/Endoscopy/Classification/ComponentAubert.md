# Co-tempered characters from the component tempered step

This is a conditional construction for the induction of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§§1.6 and 1.10, Proposition 5.1.2 and Theorem 5.4.1. It uses the
[component version](ComponentSystem.md) of the tempered conclusion and the
[calculation at one key](AubertAtKey.md). The latter needs multiplicity one at
the exchanged parameter. It does not require a description of the entire
packet by characters of the full center.

## Tempered input and the intersection

`componentThrough` extracts both tempered character relations and multiplicity
one at every key through the given degree. The latter follows from the
component subset condition. `extend_component` shows that installing the
Aubert family leaves this input unchanged, using invariance of the packet
and of the tempered relations at tempered keys.

`OverlapSpans` requires the comparison tests to span the support at keys
that are both tempered and co-tempered, in the chosen extension and through
the given degree. `referenceTests_of_letters` combines this with the
determinant action obtained from [generator tests](../Tempered/GeneratorWords.md)
and the smaller and early induction stages. This gives the two conditions
of the [reference comparison](LocalAubertReference.md), including the
extra determinant action in the even orthogonal case.

## Transfers and construction

`GeometricData.cuts_of_component` applies the principal reduction to the
first tempered character relation of the exchanged key and the ordered
Aubert calculation to the second. The geometric, measure, matching and
normalization data enter as hypotheses. `compare_component` combines the
result with the star and virtual signs. `of_component` additionally assumes
assignment and uses the exchanged multiplicity one to obtain the prescribed
pairing, the character relations, their pointwise versions and multiplicity
one. The endpoint equivalences also turn the two virtual identities into
identities on point tests.

`overlap_component` invokes this comparison only on the intersection, where
reference tests recover agreement with the existing packet. In
`construct_component`, the geometry is given on the **extended** system.
The reference tests pass from the original row to that extension. Agreement
on the intersection implies assignment of the installed family everywhere
in its range. At each target parameter the geometric data use this family,
so `of_component` applies. Comparing each of two matching tests with the same
packet distribution gives independence of the choice of match. The result
is `ConstructedCharacters` on the extended system. It assumes the two
reduction statements and gives no intertwining scalar identity.
