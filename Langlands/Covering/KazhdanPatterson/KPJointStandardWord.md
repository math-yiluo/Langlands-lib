# Standard words in the finite coordinates of a joint test

`KPTraceCoverData.jointStandardWord` acts on the finite covering factors in
rank two with cocycle parameter zero. All places outside the selected set
$V$ must be tame. At each such place it uses a Haar measure on the twisted
extension with the splitting topology, the compact open lift of the integral
subgroup, and `kpCoverStandardTest` for the uniformizer of
`LocalFieldData.ofInstances` on the completion. The translations enter the
adelic coordinates through `traceLocalEquiv`. These choices are the ones
used in the outside operators of `IsGenuineTrace`.

`jointStandardWord.matching` assumes spherical orbital transfer and
anti-genuine matching pairs at the selected places. It yields
`kpJointFiniteData` for the standard words on the extensions by compact
units. In the proof `kpUnitHeckeUnrestricted` supplies matching for the
initial units via `tameUnitTransfer_of_unrestricted`. At each outside
place the ordinary tail indicator is identified using the equality of
integer rings. `kpJointCompactUnit_eq` identifies the covering tail after
transport to the twisted model. The ordinary and covering letters agree
with the functions of the corresponding Hecke corner elements, including
their adjoints. Thus `tameCompactWordMatch` supplies the local hypothesis
of `kpJointFiniteData.word`.

`jointStandardWord.schwartz` independently preserves the finite
Schwartz–Bruhat condition for any initial pair satisfying it. The required
continuity on the cover follows from `traceLocalHomeomorph`. In particular,
`kpJointFiniteSchwartz_of_selected` supplies this initial condition for
selected Schwartz–Bruhat factors with their splitting topologies.
