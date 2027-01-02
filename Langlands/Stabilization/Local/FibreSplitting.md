# The geometric difference on an elliptic fibre

`FibreSplitting.Statement` gives the finite identities in the lemma and
corollary of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.3.2, pp. 1152–1154, on one elliptic matching fibre
over a nonarchimedean local field of characteristic zero. It uses both
splitting expressions of X.3.1 as the starting point.

## Data

The connected reductive source of a regular transfer block \(B\) serves
as the Levi \(\tilde M\). Its base row matches \(\gamma\).
`Fibre` identifies \(X^{\mathcal E}(\gamma)\) with the chosen rows of \(B\).
For each orbit \(e=(M',\delta)\), `Target` chooses a representative
point, representatives of its rational classes and an elliptic quotient
measure. The projected auxiliary point corresponds to the chosen point
under a chart isomorphism. Write \(r_e\) for its number of rational
classes and \(v_e>0\) for its quotient volume. The norm data on both
sides give the same \(t=d(\theta)\), and the factors in \(B\) are unitary.
The stable classes, outer orbits, data and outer groups are finite, and
the outer actions on the matching stable classes are free.

Write \(\gamma_i\) for the source representatives, \(V_i\) for their
full centralizer volumes, \(w_i=i'(\gamma_i)\), and \(x_i=x(\gamma_i)\).
`coefficient` assumes I.4.17 (5) as quoted on p. 1153,
\[
 i(\tilde M,M')=|\operatorname{Out}(M')|^{-1}r_e v_e^{-1}
     t^{-1} k(\gamma_i)^{-1} V_i .
\]

Each `Cut` consists of two sides of `FibreInversion` and two Levi maps
from the ambient space to the sides in the constant term convention.
The composed embeddings of the source agree with the prescribed
embedding of \(\tilde M\). Take the two normalized constant terms of
the ambient test classes. Form the products of invariant values
\(O_{\ell i}\), of endoscopic values on the source \(E_{\ell i}\),
and of individual endoscopic values \(U_{\ell e}\), conjugating the
first factor throughout. The ordinary transfer of each individual row
is fixed by `Side.matchesRow`.

## Identities

Use the same finite family of real weights \(d_\ell\) in both splitting
expressions. The identities hold for arbitrary such weights, so the
choice of the common Levi coefficients \(d^{\tilde G}_{\tilde M}\)
can be made separately. Set \(O_i=\sum_\ell d_\ell O_{\ell i}\)
and \(U_e=\sum_\ell d_\ell U_{\ell e}\). In `difference` the target
sum runs over stable classes \(z\) **before** division by the outer
group, with \(e\) the image of \((M',z)\). The two conclusions are
\[
\begin{aligned}
 \sum_i w_i O_i-\sum_{M',z}i(\tilde M,M')r_e^{-1}v_e U_e
 &=\sum_i w_i\left(O_i-t^{-1}x_i^2\sum_{e\in X^{\mathcal E}(\gamma)} U_e\right)\\
 &=\sum_\ell d_\ell\sum_i w_i(O_{\ell i}-E_{\ell i}).
\end{aligned}
\]
The first line uses `MatchingClasses` and `GeometricFibreSumStatement`.
The second uses the weighted identity of `FibreInversion.Statement`.
These are fibre identities. Construction of the charts, identification
of the splitting coefficients and integration over the elliptic locus
remain separate from the calculation.
