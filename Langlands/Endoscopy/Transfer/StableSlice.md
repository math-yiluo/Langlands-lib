# Stable lifting through a semisimple slice

`Descent.StableSliceStatement` gives a geometric criterion for `Chart.Lifts`
in `Transfer.SemisimpleDescent` over a nonarchimedean local field. Write
$Y$ for the ambient stable space and $V$ for the stable space on the
connected centralizer. On both sides $SO$ denotes `Descent.stable` of
`Transfer.SemisimpleDescent`. It sums the raw auxiliary orbital integrals of
`Transfer.Orbital` over the chosen rational representatives, using the
quotient measures of `SimultaneousTransfer.Stable`. Neither side includes
a square-root discriminant.

For a chart $D$, `Chart.TargetGeometry` asks for auxiliary slice coordinates
$B$ satisfying `TargetSlice.IsChart` of `Transfer.SliceTube`. Write $j$ for
the inclusion of acting groups on rational points, $L$ for the auxiliary
lift, and $W$ for its specified clopen region in the lower auxiliary group.
There must be a fixed $b\in\mathbb C^\times$ such that eventually along
`D.filter` there is an upper kernel point $c$ satisfying
$\chi_Y(c)^{-1}=b\,D.\mathrm{weight}(p)$ and the following `TargetSlice.Row`
conditions for the upper point $p$ and the lower point $q=D.q(p)$.

* For each $w\in W$, the central translate $cL(w)$ is geometrically
  conjugate to $p$ exactly when $w$ is geometrically conjugate to $q$.
* For every chosen rational representative $x$ of the lower stable class,
  all its rational conjugates belong to $W$. The translate $r=cL(x)$ is
  regular and satisfies `TargetSlice.Compatible` with $x$. Every rational
  element fixing $r$ under the lifted action belongs to the image of $j$.
  The neutral stabilizer of the projection of $r$ is the image under $j$
  of the neutral stabilizer at the projection of $x$, on rational points.
  The corresponding Haar measures, pushed into the upper acting group,
  agree.

Then for every lower auxiliary test $f$ there is a single upper auxiliary
test $g$ such that eventually along the same filter
$$
 SO_Y(p,g)=D.\mathrm{weight}(p)\,SO_V(D.q(p),f).
$$
The central point $c$ can vary with the row. The hypotheses do not require
that different lower representatives give different upper rational classes.
This internal criterion leaves construction of the slice and verification
of its geometry and measure normalizations open.
