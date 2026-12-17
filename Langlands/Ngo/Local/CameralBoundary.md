# The geometric boundary in cameral coordinates

`Langlands.Ngo.Local.CameralBoundaryStatement` compares the boundary
from the closed fibre with the image of the full centre in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.9.1 and
Proposition 3.9.7, pp. 49–53. It uses the boundary evaluation on
integral sections together with the calculation in `CameralCentreFormula`.

Let \(G\) be a smooth affine group scheme over \(K[[t]]\) for an
algebraically closed field \(K\). Write \(S\) for its special fibre and
\(\mathrm{red}\) for reduction of integral sections to the component
quotient of \(S(K)\). Suppose there are

* a homomorphism \(l\) from geometric loops in \(G\) to generic fixed
  Weil points and a class homomorphism \(f\) on the latter satisfying
  `HasCameralClass` for the chosen branch, with values in \(M=Y_I\),
* sections \(\mathrm{sec}(\chi)\) indexed by \(K^\times\)-valued
  characters of \(X/Q\), meeting all reduction components, whose loops
  map under \(l\) to the generic central points defined by the same
  constant characters,
* a homomorphism \(\delta\) from the component quotient of \(S(K)\)
  to \(P_0\) and an identification \(e:P_0\simeq M\) such that for
  every integral section \(x\),
  \[
    e(\delta(\mathrm{red}(x)))=f(l(\mathrm{sectionLoop}(x))).
  \]

In the Picard application \(P_0\) is the component group for the
relative identity component and \(\delta\) includes projection to
components after the geometric boundary. The displayed formula uses
the actual restriction of the section to the punctured disc.
`centrePoint` identifies the indexing characters with sections over
\(K\) of the diagonalizable group with character group \(X/Q\).
Thus one can use constant sections coming from the centre map on the
characteristic base.

The conclusion identifies both the transported image of \(\delta\)
and the classes of all integral sections with the classes of
restrictions of integral central characters under `weilCentre`.
The characters on the right may take values in all of \(K[[t]]^\times\).
Only the evaluation on constant characters is assumed for \(l\).
