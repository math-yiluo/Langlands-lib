# Joint normalization from walls detected by nilradical weights

`ArthurNormalization.DetectedWalls` requires a weight in the source
nilradical absent from the target for each ordered adjacent pair. This
local condition suffices to count the chambers and to test the direction
of an unramified line. The argument concerns the adjacent steps of
AGIKMS, §§2.1–2.3, and the weight products in Arthur,
*The Endoscopic Classification of Representations*, §2.3.

## Counting chambers

Suppose two chambers have the same set of nilradical weights. If their
distance is positive, take the first step of a shortest gallery.
[WeightPartition.between](AdjacentFrame.md) puts every common weight
in the intermediate chamber. This contradicts the loss of a weight at
that first step. Thus the map to the power set of the finite set of
restricted coroots is injective. `DetectedWalls.finite` uses only the
weight partition and the chamber distance axioms besides detection.

## Projection onto the parameter line

Fix an [unramified gallery](UnramifiedGallery.md) with direction $d$.
The exponent of any nilradical weight is nonzero at $d$. For a weight
outside the positive system, [`exponent_ne`](JointGallery.md) uses the
opposite sign in the source chamber and negates its exponent.

For an adjacent pair let $b$ be the functional supplied by
[`AdjacentHeightWalls`](PadicAdjacentRegularity.md).
Each lost weight belongs to the corresponding separating Levi by
`WeightPartition.mem_iff`, so its exponent vanishes on $\ker b$.
Detection and regularity imply $b(d)\ne 0$. Thus
$a(s)=b(s)/b(d)$ satisfies $a(zd)=z$. Since $a(s)d-s$ belongs to the
kernel, replacing $s$ by $a(s)d$ preserves every lost exponent.
For the height condition the proof writes each target radical element
as a source parabolic element times a compact element and evaluates
the Iwasawa level on this decomposition.

`transverse_of_detected` therefore supplies
[transversality](TransverseGallery.md). With finiteness, this gives
regularity on the adjacent pairs and hence the existence of a joint
normalized value in `joint_of_detected`. The gallery, detection and
height-wall hypotheses are inputs to this result.
