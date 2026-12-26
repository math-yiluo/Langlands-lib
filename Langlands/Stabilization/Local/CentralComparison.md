# The central phase in the comparison of the two spectral expansions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, X.7.2, p. 1230, pass from (1) to (2) by X.5.11, p. 1219,
and later use Fourier inversion. `CentralComparison.Statement` treats
the spectral subtraction with the extra central phase at an arbitrary
height \(X\). The convention for heights is X.5.1, p. 1206.

Fix the ordinary discrete realization `P.Realizes K S N d` and a full
endoscopic family `B` satisfying `Inputs N` and `Exhausts false`. The
finite level \(V\) contains the ramified finite places. Assume the
representations with nonzero coefficient on either side act trivially
on the positive central lifts \(z_X=\texttt{P.B.lift}\,X\) of the fixed
heights. This is a condition on the common spectrum. The normalized
discrete action already accounts for the central determinant.

Suppose \(g_p\) are adelic tests with unit factors off \(V\), given by
modulating \(g_0\) by \(\exp(-2\pi i\langle H(a),p\rangle)\). Then for
each \(X\) the functions
\[
 h_p(a)=\exp(-2\pi i\langle H(a),p\rangle)g_0(a z_X)
\]
are again adelic tests with the same omitted units, and simultaneous
matching tests \(k_{p,j}\) at \(V\) exist. Write
\(D(f)=S.\mathrm{trace}(d,f)-B.\mathrm{distribution}(f)\). The
translation identity is
\[
  D(h_p)=\exp(2\pi i\langle p,X\rangle)D(g_p).
\]

For any such level matches and any family \(T_p\) of proper expansions,
`difference` evaluates
\[
 S.\mathrm{trace}(d,h_p)+T_p^{\rm inv}
 -\sum_{j\in B.E(V)}B.\mathrm{weight}(j)
 \left(\operatorname{tr}\pi^{j}_{\rm stable}(k_{p,j})
       +T_{p,j}^{\rm endo}\right).
\]
Here the stable coefficient system is the one in `B.source j`. The
proper terms are those of `Spectral.ProperExpansion`. The hypotheses
are `AdelicInduction.Hypotheses` at each frequency, `FiniteRows` and
`InfiniteRows` for the proper comparison intervals, and the implication
from geometric induction to `LocalComparison` of X.4.9, pp. 1201–1202.
In particular the local equalities for strict overgroups of the chosen
Levi and for pairs with proper ambient Levi at the displayed finite
places, and the projected coefficient equalities of X.5.10, are inputs
as in X.7.1, p. 1225. The named reduction results are `AdelicInduction`,
`PadicInduction` and `Descent.TripletDescentStatement` for regrouping
the proper terms.

The displayed subtraction equals \(D(h_p)\) pointwise. If \(p\mapsto
D(g_p)\) is integrable, the subtraction is integrable with integral
\(\mathcal F^{-1}(D(g_\bullet))(X)\) for the Euclidean measure.
Integrability here concerns the difference. This reduction does not
establish the geometric lemma of X.7.2 or the admissibility of an
arbitrary translated test for that lemma.
