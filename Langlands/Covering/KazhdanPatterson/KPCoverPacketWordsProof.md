# Trace weights and outside words on the genuine packet

`kpCoverPacketWords` proves `KPCoverPacketWordsStatement` by applying the
packet weight formula to the trace-class operators supplied by the common
central labels. It gives the cover side of a comparison of discrete words.

## Choice of places and decomposition

`kpCentralLabelTrace` supplies the Lie group model for the pure archimedean
subgroup. Take the union of the exceptional set in `kpPacketLabelWeight`
and a finite set outside which `KPTraceCoverData.eventually_tameFixed`
gives tame fixed vectors in the reference summand. For any enlargement and
any choice of outside measures, `kpTamePacketExpansion` now gives the
pairs, including Hermitian pairs for the reference. Given the central
character and the spanning orthogonal family $A$ in the packet, use the
same result to extend $A$ to the orthogonal discrete decomposition $B$.
This fixes the pairs and the decomposition before choosing the labelling
or the tests.

## Restriction to the central character

Let $B'$ consist of the members of $B$ carrying the prescribed central
character. This is an orthogonal family of irreducible summands and contains
$A$. Apply `kpPacketLabelWeight` to $B'$ with the given labelling restricted
to this family. The auxiliary lemma `weight_pos` writes the formula using
adelic cover data and identifies the finite tests with the product defining
`kpFiniteTests`. The twisted inclusion is the local inclusion after the
change to the untwisted coordinates, and the map out of the restricted
product discards the infinite places before descent. For the single-place
map, `reverse_coordinates` identifies the inverse of a composite of two
equivalences with the composite of the inverses in reverse order. These
identities give precisely the coordinate maps used by `kpCentralLabelTrace`.

The weight formula provides the norm and continuity hypotheses. The
central label theorem then gives trace class on each label space for every
choice of the manifold test and finite tests. It also gives trace class of
the extension by zero and equality of the $B$ and $B'$ weights on $B'$.

## Evaluation and summation

For each $i$ in $A$, the common outside models let the weight formula
select an irreducible unitary restriction to the archimedean subgroup.
`joint_factor` takes the trace of the adjoint square on that restriction
as the function $p_i$. The formula gives trace class of the square and
hence the required `KPManifoldTraceFactor` witness. Using the equality of
weights, the contribution in $B$ vanishes off the label of $i$ and on that
label equals $p_i$ times the product of the selected local character
distributions. The choice of $p_i$ works for all the tests simultaneously.

Finally the extension has discrete, genuine, central and outside-fixed
range by `kpCentralLabelTrace`. The expansion for $B$ therefore applies to
this operator, giving both the word sum and the description of the supported
fibre through $A$ for the very same weights.
