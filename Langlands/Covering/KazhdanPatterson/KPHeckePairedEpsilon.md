# The paired Tate epsilon product

Fix a number field \(K\), a nontrivial continuous unitary additive
character of \(\mathbb A_K/K\), and a Hecke character \(\chi\). Use the
actual local components of the additive character and their self-dual
Haar measures in the Tate epsilon factors for both \(\chi\) and
\(\chi^{-1}\). At infinity the measures use the scales of the actual
real and complex components. Let \(S\) be a finite set of finite places
containing the supports of the additive conductor and the multiplicative
conductor of \(\chi\). Write \(E_{\chi,S}(s)\) for the product of the
Tate epsilon factors at \(S\) and at all archimedean places. With
archimedean presentations of the components of \(\chi\) and
\(\chi^{-1}\), `kpHeckePairedEpsilon` proves
\[
E_{\chi,S}(s)\,E_{\chi^{-1},S}(-s)
  = b_K^2 \prod_{v\in S} q_v^{f_v(\chi)} .
\]
Here \(b_K\) is the Haar covolume from `KPSelectedPlaceHaar`.

The proof applies `heckeGlobalFunctionalEquation_proof` to both characters
with the supplied local data. The two applications give the same completed
L-functions as meromorphic germs by uniqueness of the Euler product on the
common right half-plane and cancellation of the archimedean denominators.
The finite factors outside \(S\) are one, so the unordered finite epsilon
products equal the products over \(S\) in both equations.

Composing the two equations and cancelling the nonzero completed L-germ
gives \(E_{\chi,S}(s)E_{\chi^{-1},S}(1-s)=1\) on punctured germs. Continuity
gives the identity at every point. The conductor shift at \(-s\) changes the
second factor from \(1-s\) to \(-s\), and the multiplicative conductor
exponents of \(\chi\) and \(\chi^{-1}\) agree.
