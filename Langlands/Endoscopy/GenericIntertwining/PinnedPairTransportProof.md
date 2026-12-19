# The pinned twist and the polynomial of a tempered pair

`pinnedPairTransport` proves `PinnedPairTransport`. The symmetry comes
from Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, [arXiv:2410.13504v3,
§2.4, pp. 42–44](https://arxiv.org/pdf/2410.13504v3#page=42).
On p. 43 the identification of the pinned twist with the conjugate
dual and simultaneous conjugation invariance of the tensor product
L-factor enter the calculation of the ratio $A$. Here we prove the
polynomial identity on the representation side using the symmetric
Rankin–Selberg integral characterization.

Write $C$ for entrywise application of the continuous field involution
$c$ to matrices of either rank. Write $\theta\tau$ for pullback of a
representation $\tau$ by the pinned twist. For a fixed polynomial $P$,
character $\psi$ and self-dual measure $\nu$, each step in the diagram
preserves the symmetric polynomial relation.

$$
(\pi,\sigma^\vee)
\longmapsto (\sigma^\vee,\pi)
\longmapsto (\sigma^\vee\circ C,\pi\circ C)
\simeq (\theta\sigma,(\theta\pi)^\vee).
$$

## Passing between the two definitions

`PinnedPair.tempered_iff` identifies `IsBlockPairLPolynomial` for
irreducible tempered inputs with `IsPadicSymmetricLPolynomial` on their
underlying representations. For each input,
`TemperedStrict.tempered_single_datum` supplies a standard module with
one tempered block and an equivalence to the given representation.
The equivalence gives a Langlands quotient map. Evaluating the block
pair condition on these two presentations and transporting along the
equivalences gives the integral condition. Conversely, transport back
to these standard modules and apply
`isLanglandsPairLPolynomial_of_standardModule` with
`glRegularLanglandsDataUniqueness` in both ranks. This yields the
condition for all presentations.

## Simultaneous field transport

`PinnedPair.padicAut` views $c$ as an automorphism over $\mathbb Q_p$.
Indeed, composing the structure map with $c$ agrees with the original
map on $\mathbb Q$, hence everywhere by continuity and density.
`PinnedPair.map_additiveHaar` uses the additive Haar modulus of $c$.
Its square is the modulus of the identity. Since it is nonnegative,
it equals one, so $c$ preserves the given additive Haar measure.

For `PinnedPair.entrywise_iff`, the pullback $\chi=\psi\circ c$ is
nontrivial by surjectivity. Choose $a\in F^\times$ with
$\chi(x)=\psi(ax)$ by `exists_unit_scale_eq`. The field transport
equivalence `FieldTransport.isPadicSymmetricLPolynomial_comp_iff`
gives the relation on the two pullbacks with character $\chi$ and
the same measure. Apply
`Padic.isPadicSymmetricLPolynomial_characterChange` in reverse to
restore $\psi$. This argument works in either rank order and uses only
the underlying additive Haar measure during the change of character.
It imposes no condition $\psi\circ c=\psi$.

## Reversal and the duals

The first arrow uses `Padic.isPadicSymmetricLPolynomial_comm` and the
second uses `PinnedPair.entrywise_iff`. For the final equivalence,
`ECR.SymmetricBlocks.pinnedDualEquiv` identifies $\theta\sigma$ with
$\sigma^\vee\circ C$. For the other entry,
`PinnedPair.dualPinnedEquiv` applies the same result to $\theta\pi$
and evaluates its intertwining identity at $C(g)$. The two pinned
twists cancel on the source, and $C(C(g))=g$ on the target. This gives
an equivalence from $\pi\circ C$ to $(\theta\pi)^\vee$.
`IsPadicSymmetricLPolynomial.congr_equiv` transports $P$ along the
inverse of the first equivalence and the second equivalence.

To use `tempered_iff` at both ends, the proof writes the positive
ranks as successors. Pullback by the pinned continuous group
automorphism preserves irreducibility and temperedness. Temperedness
also passes to the smooth dual, and admissibility together with
cofinality of compact open subgroups gives irreducibility of the
duals of $\sigma$ and $\theta\pi$. Thus the final block pair has the
same polynomial $P$ with the original $\psi$ and $\nu$.
