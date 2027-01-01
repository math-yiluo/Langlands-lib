# Common Levi height differences after centralizer motion

`leadingHeightMotion` proves `LeadingHeightMotionStatement`. For the two
fields, it chooses reference elements of the original subsystem before
any centralizer move. For each pair of moves to a common admissible
position, it factors the translated representatives through the original
subsystem. The remaining ambient motions have a common target and common
central height. The two subsystem heights agree in common coordinates
after subtracting the respective reference heights.

## Finding a common source

Restrict the original and changed transports to the subsystem in each
field. Uniqueness of restriction identifies the original transports with
each other and likewise the changed transports. For an admissible target
of the changed ambient transport, the proof constructs a common source
of the original ambient transport in two steps.

1. `LeadingMotion.ambient_source` finds a source in the first field.
   `FacetRechartDescent` uses tame building descent and toral detection
   to recover a split bound in the original chart. `FacetRechartPosition`
   corrects its central height, chooses a tame representative and lifts
   the source to the original ambient apartment.
2. Use `facetAcross` inside the subsystem, with identity inclusions, at
   this source and the prescribed target. The original and changed
   charts in each field supply the four coordinate systems. Existence
   of the first motion then gives motions in both fields at these same
   positions. Only the motions are needed from the comparison.

Thus the maximal apartment hypothesis for the original subsystem in
the first field suffices for the descent step.

## Fixing the reference and factoring the translates

Apply this construction first at the given target \(w\). Write \(z_0\)
for the common source and \(p_0,p'_0\) for the resulting subsystem
elements. These are the two fixed references.

Now lift the new centralizer position \(w'\) to a common changed ambient
position \(z\) by `liftPosition`. The centralizer motions still carry
\(w\) to \(z\) on their charts, since the lift preserves the relevant
roots and characters. `LeadingMotion.extend` with `facetCrossExtension`
extends the motions to the changed ambient charts. The left composition
law for `CarriesTo` shows that the translated representatives carry the
initial position \(v\) to \(z\) across the changes.

Apply the common source construction again at \(z\), obtaining \(v'\)
and subsystem elements \(p,p'\). In each field `LeadingMotion.factor`
extends the subsystem motion and removes it from the translated
representative by left division. The quotient carries \(v\) to \(v'\)
in the original chart. Subtracting the reference character equation
cancels the valuation of the geometric change. The resulting subsystem
height difference and ambient height are evaluations of the projections
of
\[
  (z-v')-(w-z_0) \quad\text{and}\quad v'-v
\]
onto the flats for \(S\) and \(R\), respectively. The projection formula
uses invariance of the original metric. Both rational displacements and
both projections are common to the two fields, as required.
