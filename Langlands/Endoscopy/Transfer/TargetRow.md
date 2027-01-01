# Strong auxiliary rows in a semisimple slice

`Langlands.Endoscopy.Transfer.Descent.TargetRowStatement` is an internal
criterion for the row condition in `StableSlice`. The ground field is a
nonarchimedean local field of characteristic zero. The lower group \(V.H\)
is identified with the neutral stabilizer of the semisimple base point
\(a\) in \(Y.H\), and the lower twist on \(V.H\) is the identity.
Write \(j\) for the inclusion. The slice sends \(z\) to \(j(z)a\).

There is an invariant open identity neighborhood \(U\) in \(V.H(F)\).
Take any auxiliary slice \(B\) whose domain \(W\) projects into \(U\).
Let \(p,q\) be regular auxiliary points, strong after projection for
their respective norm data, with the projection of \(p\) geometrically
conjugate to the slice image of the projection of \(q\). A unique
rational central parameter \(c\) makes \(c B.\mathrm{lift}(q)\)
geometrically conjugate to \(p\). Here and below multiplication by \(c\)
uses the upper central inclusion.

For the same \(c\), the conclusion `B.Row p q c` holds under the following
additional conditions.

* \(q\) belongs to \(W\). The full algebraic stabilizer of \(a\) is
  connected, or `Slice.NoFusion` holds between the projection of \(q\)
  and the projection of each point of \(W\). This last condition means
  that whenever the full geometric stabilizer of \(a\) conjugates the two
  included points, they are conjugate over the algebraic closure in \(V.H\).
* The lift carries the geometric class of \(q\) in \(W\) into that of its
  lift. Every lower rational orbit of the chosen stable representatives
  lies in \(W\).
* At each such representative the lower centralizer measure pushed
  forward into \(Y.H(F)\) agrees with the corresponding upper measure
  at its regular translated lift.

The row conclusion detects the lower geometric class on all of \(W\),
proves regularity of the translated representatives and compares their
stabilizers and measures. The criterion comes from combining the
strong-class projection bijections of `AuxiliaryClassesStatement` with
the geometric transporters and neutral stabilizer comparison of
`SliceCentralizerStatement`. Conjugacy by a disconnected full stabilizer
can join several lower geometric classes. The criterion makes no
assertion of automatic separation in this case.
