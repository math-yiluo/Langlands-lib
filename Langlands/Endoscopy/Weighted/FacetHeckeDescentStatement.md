# One step towards the base alcove

For regular positions \(c,p\), let \(d(c,p)\) count the distinct walls
separating them, using `Separates` and `Transport.IsWall` from
`FacetIwahoriHecke`. This extends the count used for the length of a
motion to arbitrary regular targets.

`AlcoveStepStatement` uses the same single-field hypotheses on the chart
and the base alcove as the Bruhat formula in `FacetHeckeFormula`.
If \(d(c,p)>0\), there exists a simple reflection \(s\) at \(c\) with
\(d(c,p)=d(c,sp)+1\). The target \(p\) need not be given as the image of
\(c\) under a motion. Specializing to \(p=n^{-1}c\) gives the geometric
step used in the right descent argument for the Iwahori–Hecke presentation.
