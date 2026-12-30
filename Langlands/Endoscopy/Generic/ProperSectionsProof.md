# Proper packet induction from local sections

`Langlands.Endoscopy.Generic.properSections` proves
[`ProperSectionsStatement`](ProperSections.md) at all its universe levels.
It gives a conditional nonarchimedean form of AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, Theorem D.1.2
(p. 180) and §D.3 (pp. 182–188), `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

Apply [`properInduction`](ProperInductionProof.md) with the given
algebraicity hypothesis and \(1 < |Q.I|\). For every proper \(x\) and
every \(D\in A.\mathrm{packets}(x)\), retain both the character identity
`ECR2` and the strong packet conjecture `LowerStrong` for every lower
Whittaker datum. It remains to construct `EndoscopicPacket.Germs` for
each such \(D\) from its `EndoscopicPacket.Sections` data.

## Regular slices on one side

The helper `slices_of_section` chooses an `OrbitTerm` \(N_r\) for each
regular index \(r\) using the quotient measure in `GermModel.OrbitFiber`.
Its point is the given representative and its integral is the prescribed
regular distribution. The fiber decomposition puts all these points over
\(f(0)\), and the orbit separation hypothesis distinguishes their indices.

Write \(x_i\) for the points in the base row. The section law gives a
common value of \(f(x_i)\) and preserves equality of values under dilation
by \(c^2\). Induction gives a common value of \(f((c^2)^n x_i)\) for
each \(n\). For the index \(j\) supplied by the section law at \(r\),
contraction and continuity of scalar multiplication give
\((c^2)^n x_j\to 0\). Continuity of \(f\) and continuity of the local
section \(\eta\) at \(f(0)\) now give
\[
   \eta(f((c^2)^n x_j)) \longrightarrow \eta(f(0)) = N_r.x .
\]
Together with invariance, separation, local conjugacy and the two
stabilizer intersection masses, this supplies the hypotheses of
[`sectionSlices`](../Tempered/SectionSlicesProof.md). Its compact open
test isolates the chosen regular term and, for all large \(n\), the
corresponding dilated row term with the prescribed normalization.

## Comparison for a proper realization

Set \(\Delta(a)=(\Delta_w/\Delta_{\mathrm{opp}})\,\mathrm{pair}(a)\).
At the distinguished orbit \(a_0\), the assumed pairing is one. The
second conclusion of the scalar calculation in
[`weilTransfer`](../Tempered/WeilTransferProof.md), applied to both
Kottwitz identities, gives
\[
   \mathrm{fourierTransferFactor}(\psi,\beta,\beta')\,
       (\Delta_w/\Delta_{\mathrm{opp}})=1 .
\]
This identifies the inverse ratio in `CosetIntegrals` with the Fourier
factor required by [`germGeometry`](GermGeometryProof.md).

Using the two given Lie brackets, apply
[`discriminantRay`](../Tempered/DiscriminantRayProof.md) to the
simultaneous square shifts to obtain a common ray. Apply
`slices_of_section` to the source row with weights \(\Delta\) and the
endoscopic row with weights one. Now `germGeometry` combines the ray and
slices with the orbit fibers, Whittaker lattices, Weil data, coset tests,
dimension equations, orbital neighborhoods and contraction hypotheses.
Take the resulting `GermComparison` together with the supplied measure
properties, additive character, finite index types and lower Whittaker
data to construct the required germs. This completes the application of
`properInduction`, giving a unique \(w\)-generic member of \(Q\) whose
pairing is identically one. The local data for each realization remain
hypotheses of this implication.
