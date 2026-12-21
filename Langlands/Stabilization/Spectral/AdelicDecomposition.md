# Decomposition by infinitesimal and spherical characters

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, X.5.3, p. 1208, immediately after (v), write
\[
   \pi=\sum_\nu \pi_\nu,\qquad
   \pi_\nu=\sum_{c^V}\pi_\nu(c^V)
\]
when all components are unramified outside \(V\).

`AdelicDecompositionStatement` takes \(V\supseteq V_{\rm ram}\) and
a semi-finite coefficient function in the setting of `AdelicSemiFinite`.
It asserts both identities as `HasSum` in the product topology on the
coefficient functions. This means convergence at each index separately.
Each part is itself semi-finite for the original levels and norms. The
spherical character uses the outside Hecke algebra with level volume one.

For an adelic test \(f\) in prescribed global compact types \(\mathcal K\),
the statement also gives
\[
   \operatorname{tr}\pi(f)=\sum_\nu\operatorname{tr}\pi_\nu(f),
   \qquad
   \sum_{c^V}\operatorname{tr}\pi_\nu(c^V)(f)
      =\sum_i(\pi_\nu^{\mathcal K})_i\Theta_i(f)
      =\texttt{traceAt}(a,\nu,f).
\]
Here \(\Theta_i\) uses the same full adelic left Haar measure as
`AdelicCharacter`. The first series is grouped as in X.5.3(v). The second
series has finite support for each fixed \(\nu\) and \(f\), as expected
from the finite length of the restriction to the chosen types. These
assertions concern the indicated order of summation. They do not assert
absolute summability of the family indexed jointly by both labels.
