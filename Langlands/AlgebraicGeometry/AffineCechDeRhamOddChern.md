# First Chern classes that are odd under two involutions

Let \(f\colon X\to\operatorname{Spec}R\) be smooth and separated with \(X\)
quasi-compact, and suppose the relative differentials of \(f\) have a finite
free global frame. Let \(W\) be a finite affine open cover of \(X\), and let
\(\sigma_1,\sigma_2\) be commuting involutions of \(X\) over the base with
commuting involutive chart assignments \(\tau_1,\tau_2\) on \(W\) such that
\(\sigma_k\) maps \(W_j\) into \(W_{\tau_k(j)}\).

`exteriorCechH2Pullback_firstChernClass_of_inverse`: if
\(\sigma^*L\otimes L\cong\mathcal O_X\), then the degree-two pullback along
\(\sigma\) of the first Chern class of \(L\) on a cover stable under \(\sigma\)
is its negative. By `firstChernClass_pullback` the pullback is the first Chern
class of \(\sigma^*L\) with the pulled back frames, and `firstChernClass_inverse`
gives the sign.

`exists_odd_firstChernClass`: if \(L\) is a line bundle with
\(\sigma_k^*L\otimes L\cong\mathcal O_X\) for \(k=1,2\), there is a class
\(c\in H^2_{\mathrm{dR}}(X/R)\) computed on \(W\), with
\(\sigma_k^*c=-c\) for both involutions, whose refinement to some finite
affine refinement \(V\) of \(W\) on which \(L\) has frames is the first Chern
class of \(L\). The refinement \(V\) is chosen stable under both involutions
with compatible chart assignments (`exists_symmetricTrivializingRefinement`);
refinement is bijective in degree two in the presence of the global frame
(`refinementH2_bijective`), and it commutes with the pullbacks
(`refinementH2_exteriorCechH2Pullback`), so oddness of the first Chern class on
\(V\) transfers to \(c\).
