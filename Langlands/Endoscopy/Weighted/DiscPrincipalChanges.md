# Principal changes in the disc presentation

Use the setting of `DiscProduct.orbitPresentation` over an algebraically
closed field, evaluated at that field. Let the curve be smooth,
separated and integral with Noetherian underlying space. Choose disc
coordinates at every point and a finite set of closed marks. Take a
smooth affine group scheme acting on \(V\), an affine invariant map
\(\chi\), a parameter and a reference Higgs object with integral disc
frames at the marks. The commutative group scheme \(J\) on the
characteristic base is affine, flat and locally of finite presentation.
Its stabilizer evaluation gives a gerbe presentation on an open \(O\).
Assume the parameter off the marks lands in an open whose inverse image
by \(\chi\) is contained in \(O\), and that every centralizer torsor on
each marked punctured disc has a section.

Let \(p,r\) be rational frames of Picard torsors \(B,D\) respectively.
For a marked tuple \(z\), `orbit_change_labels` says that a change from
\(B\) to \(D\) over \(z\) exists precisely when there is a rational
centralizer point \(g\) with
\[
  \pi(g)L_B(p)= L_D(r)e(z).
\]
Here \(\pi\) is `principalLabels`, \(L\) denotes the labels of a rational
frame, and \(e\) extends a tuple by the identity. By `orbit_change_iff`
the required comparison identifies \(B\) with the product of \(D\) and
the torsor glued from \(z\). Use `iso_iff_principalLabels` in this
order and apply `rationalLabels_product` to the frame formed from
\(r\) and `loopRationalFrame`.

`orbit_generate_frame` uses the marked part of \(p\) as \(z\) and takes
\(D\) to be the representative of its away part from `realizeAway`.
The displayed equality holds with \(g=1\) by `rationalLabels_split`.

For away families \(A,D'\), `orbitPrincipalEquiv` gives a bijection from
rational points with marked labels \(z\) and away classes taking \(A\)
to \(D'\) by multiplication, to changes over \(z\) between the chosen
representatives. Indeed `principalLabels_split_iff` combines these
conditions into \(\pi(g)A=D'e(z)\). If either set is empty, both are.
Otherwise choose one change and one solution. By cancellation all
solutions form one fibre of \(\pi\), identified by `principalLabelsFiber`
with the global sections. The chosen change identifies the other set
with these same sections via `orbitChangeSections`. This constructs
bijections of sets and makes no assertion of compatibility with
composition.
