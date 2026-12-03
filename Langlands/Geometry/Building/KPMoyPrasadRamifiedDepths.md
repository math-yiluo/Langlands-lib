# Integral depth windows for ramified Moy–Prasad comparison

`MoyPrasadIntegralDepthWindowStatement` concerns two apartment presentations
over the same maximal unramified field, whose centralizers are tori. For each
presentation the depth group is the minimal congruent Moy–Prasad subgroup,
and the Lie lattice is that of its smooth integral model.

Given real depths \(0<r\le s\le 2r\), the theorem
`moyPrasadIntegralDepthWindow` gives a bound \(E\). For every integer
\(e\ge E\), one has \(e>0\) and there are integers \(0<n\le m\le 2n\).
In both presentations the groups and Lie lattices are constant on the closed
intervals \([n/e,r]\) and \([m/e,s]\). The pair \(n,m\) satisfies
`MoyPrasadCongruenceRange` with \(r_0=0\).

## Proof

`moyPrasadDepth_exists_left_const` obtains a left interval of constancy for
the group from `minimalCongruentMoyPrasad_exists_left_const`. At each depth
in that interval the two smooth models have the same integral points.
The identity on the generic fibre extends in both directions, so
`IntegralModel.lieLattice_eq_of_integralPoints_eq` identifies their Lie lattices.
At each of the two depths, taking the larger of the two left endpoints gives
an interval valid for both apartment presentations.

For open left endpoints \(a<r\) and \(b<s\),
`exists_integral_depths_in_left_windows` takes \(n=\lfloor er\rfloor\) and
\(m=\min(\lfloor es\rfloor,2n)\). Choose \(E\) so that
\(e(r-a)>1\) and \(e(s-b)>2\) for all \(e\ge E\). The floor inequalities give
\(ea<n\le er\). They also give \(eb<\lfloor es\rfloor\) and
\(eb<2n\), since \(2n>2er-2\ge es-2\). This gives \(eb<m\le es\).
Monotonicity of the floor gives \(n\le m\). Dividing by \(e\) places the
two closed intervals inside the original left intervals, even at \(s=2r\).

## Source

The depth conventions and congruence range come from Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Definition 7.3.3, Definition
B.10.8, §13.3.1 and §13.5, registered as
`kaletha-prasad-2023-bruhat-tits-new-approach` with SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The Lie-lattice step uses `IntegralModel.smoothHomExtension` through
`IntegralModel.fixedField_hasSmoothHomExtension`, the strictly Henselian
group-scheme form of Corollary 2.10.10 and Remark 2.10.19.
The discrete-jump conventions are
explained in the replacement for §1.6 in the corrections of 1 November
2024, PDF pp. 21–23, registered as `kaletha-prasad-2024-corrections` with
SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
The simultaneous intervals and the floor estimate are derived from these
conventions and the left continuity and Lie-lattice results above.
