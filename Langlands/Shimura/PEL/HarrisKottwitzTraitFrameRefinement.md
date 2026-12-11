# Integral refinement points from a single away frame

`FixedTuple.traitFramedTuple` keeps the underlying tuple of a trait fixed
point and takes the orbit of the given away frame at the chosen tame level
over the geometric residue field. An arrow with transporter \(1\) sends this
tuple to the one built from the same frame at the target level, since their
orbits at the identity point agree.

If the frame represents the original level of the fixed tuple, the
represented point of the framed tuple at a refinement maps back to the
original point. This follows by compatibility of `tuplePoint` with the
level map and the component class equality in `FixedTuple.represents`.
