# Outer averaging of lifted characters

Arthur, *The Endoscopic Classification of Representations*, §3.5,
pp. 153–156, (3.5.2)–(3.5.6), uses a lifted intertwiner on an induced
representation. On p. 163, after (3.5.12), the interpolation needed on
symmetric tests concerns outer orbits of these triples.
`LiftedAverageStatement` gives a criterion for passing from ordinary
inducing blocks to the averaged formula of `StandardTraces.Realizes`.

Fix a symmetric test space $Q$ on $H$ and an ordinary test space $V$ on
$H'$, each with its own Haar measure. For a lifted trace $T$ on $Q$ and
one $S$ on $V$, `Transport` requires a measure-preserving topological
group isomorphism $\sigma:H\to H'$ and a bounded linear isomorphism $I$
from the induced space of $S$ to that of $T$, with
\[
 R_T(\tilde r_T)\pi_T(x)I=a I R_S(r)\pi_S(\sigma x).
\]
The complex scalar $a$ allows a change of representative. The element $r$
can be any element of the finite extension for $S$.

Assume the trace-class ideal laws, trace linearity and rectangular
cyclicity. For a finite list of these transports with the same $T$, if
$g(x)=\sum_j c_j f_j(\sigma_j x)$ lies in $Q$ and $f_j\in V$, then
\[
 T(g)=\sum_j c_j a_j\operatorname{tr}\bigl(R_{S_j}(r_j)\pi_{S_j}(f_j)\bigr).
\]
Only the sum of pullbacks needs to lie in $Q$.

For `StandardTraces.Blocks` take $H'=H$ and use the same Haar measure.
Supply the inducing blocks on ordinary tests, a bijection of labels
matching their character values at the inverse lifts, and the
composition-factor formula for each standard module. Assume that outer
averages lie in $Q$ and that each outer translate is transported to its
chosen row with scalar one. With `StandardFourierStatement` and the
finite R-group trace result, the lifted character on the average is the
sum of the corresponding ordinary rows divided by the size of the outer
index set. This normalization counts repetitions coming from stabilizers.
