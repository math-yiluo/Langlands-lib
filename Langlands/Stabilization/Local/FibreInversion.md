# Weighted inversion on a matching fibre

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.3.2, pp. 1152–1154, use inversion of the transfer factors
to compare the two products after splitting. `FibreInversion.Statement`
gives the inversion and the pairing calculation for one regular block
over a nonarchimedean local field of characteristic zero.

## The two kinds of rows

Take a `LocalFamily.RegularBlock` with connected reductive source \(M\).
The columns \(i\) are rational representatives on the common locus.
The rows \(j\) are the chosen regular auxiliary points. The block includes
the equality of the two cardinalities and a permutation separating each
pair of distinct columns by the ratios of transfer factors.
`MatchingClasses` identifies the locus with a stable class and the number
of columns with \(k(\gamma_i)\). Put
\[
 c_i=|\operatorname{Cent}_M(\gamma_i,F)/
           \operatorname{Cent}_M^0(\gamma_i,F)|,\qquad x_i=c_i/k(\gamma_i).
\]

Each `Side` uses an ambient weighted comparison with source Levi \(M\).
It assigns to every \(j\) an elliptic datum of this comparison and a
regular auxiliary point. Its stable evaluation must be geometric and
its ordinary transfer must give the chosen row on all tests. The sides
may have different ambient spaces. The test on each is an invariant
class, so it may in particular be the corresponding constant term in
the splitting formula.

Write \(u_i\) for `Side.source`, the endoscopic weighted integral
on the source evaluation at \(\gamma_i\), and \(U_j\) for `Side.target`,
the individual endoscopic weighted integral on the assigned stable
evaluation. With \(\Delta_{ji}\) the transfer factor and \(r_j\) the
positive square root of the twist determinant in row \(j\), `Recovers`
gives the formula on p. 1153 in these coordinates,
\[
 u_i=x_i\sum_j r_j^{-1}\Delta_{ji}^{-1}U_j.
\]

## The pairings

Let \(v,V\) denote the analogous values on the second side. `Pairings`
assumes a common determinant \(t=d(\theta)\) and
\(\overline{\Delta_{ji}}=\Delta_{ji}^{-1}\). Put
\(S=\sum_j\overline{U_j}V_j\). For elliptic measures with common
full centralizer volume the result is
\[
 \sum_i i'(\gamma_i)\overline{u_i}v_i
 =\sum_i i'(\gamma_i)t^{-1}x_i^2 S.
\]
This retains the density and square in the lemma on p. 1152. With
all \(c_i=1\) the separate unweighted conclusion is
\(\sum_i\overline{u_i}v_i=t^{-1}x_i S\) for any \(i\), the form
of the remark on p. 1153. This last conclusion is restricted to
component index one. The weighted identity permits other indices.
Identification of the chosen rows with a full set of outer orbits
and integration over the elliptic locus are separate steps.
