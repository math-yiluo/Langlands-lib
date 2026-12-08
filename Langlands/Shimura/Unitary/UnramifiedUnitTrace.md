# Unit trace at an unramified fixed place

For a finite place of a CM field fixed by conjugation and unramified over its place in the totally real subfield, `fixedPlaceTraceElement` chooses an integer in the completion whose conjugation trace is a unit. The trace is taken in the valuation ring using `fixedPlaceStar`.

The proof lifts a uniformizer from the totally real completion. Ramification index one makes its image a uniformizer, and conjugation fixes the image. Suppose all traces belong to the maximal ideal. Unit norm surjectivity gives a unit \(u\) of norm \(1+\pi\), where \(\pi\) is the lifted uniformizer. The conditions on the trace of \(u\) and on the trace of \(1\) imply \((u-1)(u+1)\) lies in the maximal ideal and hence \(u=1+\pi z\) for an integer \(z\). Expanding the norm and cancelling \(\pi\) gives \(1=z+z^*+\pi zz^*\), which belongs to the maximal ideal under the trace hypothesis. The argument applies in residue characteristic two.
