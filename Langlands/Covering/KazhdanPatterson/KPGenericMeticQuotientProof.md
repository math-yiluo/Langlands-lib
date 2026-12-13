# Meticity of generic quotients under rank coprimality

`Langlands.KazhdanPatterson.kpGenericMeticQuotient` proves
`KPGenericMeticQuotientStatement`. Let $F$ be a characteristic-zero
nonarchimedean local field, $r\ge 1$, and $n>0$ coprime to every integer
from $2$ through $r$. If a metic representation of $\mathrm{GL}_r(F)$
surjects onto a generic representation $\pi$, then $\pi$ is metic.
The normalized induction presenting the source may be reducible.

## Proof

Realize $F$ as a $p$-adic field for its residue characteristic $p$ via
`LocalFieldData.toPadicTopologicalData`. Throughout the proof,
`isEssentiallySquareIntegrable_iff_padic` identifies the condition in
`IsKPMeticRepresentation` with the one used by the segment classification.

Compose the given surjection with the inverse of the equivalence presenting
the source as a normalized product. In `MeticQuotient.present`, apply
`segmentEssentialSquareIntegrableClassification` to each inducing block.
The segment degrees agree with the original block sizes. Substituting this
equality of size functions retains the same quotient map and gives a product
of segment heads with data $d$.

Fix $\zeta\in\mu_n(F)$. For a segment $\Delta$ of length $m$ with
supercuspidal base $\sigma$, put $z=\omega_\sigma(\zeta)$. The determinant
norm of a scalar matrix of order dividing $n$ is one, so real determinant
twists act trivially on this scalar. Hence every member of $\Delta$ has
scalar character value $z$ there. By `segmentConstituentCentralCharacter`,
the head has character $\omega_\sigma^m$ times the restriction to scalars
of $|\det|^{(m-1)/2}$, giving value $z^m$.

For each original block `kp_scalarCharacter_unique` identifies this character
with the supplied one. Thus $z^m=1$, and $z^n=1$ since $\zeta^n=1$.
As $1\le m\le\deg\Delta\le r$, the order of $z$ divides two coprime
integers, also when $m=1$. It follows that $z=1$. This proves triviality on
$\mu_n(F)$ for every cuspidal class in the content of $d$.

Now `genericSegmentProductExhaustion` presents $\pi$ itself as a product of
segment heads with data $g$. Apply
`segmentHeadProductSubquotientCuspidalSupportIndependent` to the two
quotient maps onto the irreducible $\pi$, using the inverse isomorphism for
$g$. Both multisets of cuspidal members are supercuspidal supports of
$\pi$, so `glSupercuspidalSupportUniqueness` makes them equal. Each base
in $g$ occurs in this common multiset. The same character formula therefore
gives value one for every head of $g$ on $\mu_n(F)$. These heads are
irreducible and, by `segmentSpecialEssentialSquareIntegrability`, essentially
square-integrable. Together with the isomorphism for $g$ they witness
`IsKPMeticRepresentation n π`.
