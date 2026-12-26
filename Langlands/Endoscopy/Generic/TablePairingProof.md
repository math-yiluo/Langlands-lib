# Computing each value of the generic character

`tablePairing` proves `TablePairingStatement`. It first applies
`principalCalibration` at the source. This gives `UnitMultiplicity`, the
first half of the conclusion, and fixes the unique index $i$ whose member
has a nontrivial space of Whittaker functionals. It remains to show that
the component character of this member takes the value one at every
element $v$ of the component group. At the identity, trace compatibility
with the connected additive character gives value one by
`ClassicalPacket.trace_one`.

For another element $v$, use the packet equivalence to write $v$ as the
image of an element $z$ of the multiplicative version of the connected
label group; then $z$ is not the identity, so its additive class is
nonzero. `connectedDistribution` lifts this class to a connected sign
with nonzero full class. At the chosen split, `classicalComparison`
gives the tensor representation data. `splitDescent` uses the table's
twist identities to show that the factors are tempered and that all three
Arthur shifts vanish. `transportPrincipal` transports the identification
of each base packet and the principal multiplicity calculation along the
parameter equality of the factor. The two base identifications recover
the endoscopic datum of the table, so `ProductECR.tensorRelation` applies.

`calibratedSplit` uses the three multiplicity results in the coordinates
of the given charts. `tableComparison` then supplies the regular test
comparison. In `splitValue` the auxiliary target label is constantly one
on a one-element group. This is sufficient since the target distribution
in `splitTrace` is the unweighted product. For every regular row,
`productMultiplicity` gives a unique generic pair at its two Whittaker
data. For matching tests, `splitTrace` evaluates the finite tensor sum
representing the target and the source trace formula identifies the
weights with the component character values. Thus `regularTest` gives

$$
\sum_j \mathbf 1_{\{j\text{ generic}\}}\,\langle z,\pi_j\rangle=1.
$$

The only surviving term is the one indexed by $i$, giving value one at
$v$. The auxiliary constant label imposes no condition
on either factor's actual component character.
