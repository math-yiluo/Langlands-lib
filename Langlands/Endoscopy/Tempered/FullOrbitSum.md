# Proof of the weighted full orbital sum formula

The theorem `Langlands.Endoscopy.Tempered.fullOrbitSum` proves
`FullOrbitSumStatement` (module
`Langlands.Endoscopy.Tempered.FullOrbitSumStatement`) with its full type.
The notation follows the statement: \(L=\prod_i H_i\) with the product twist
\(\sigma\), the closed embedding \(e:L\to G\), the full form \(D\) with points
\(\delta_r\) and weights \(d_r\), the connected family \(O\), the list
\(\gamma_l\) with weights \(w_l\), and the cover with assignment
`tag : Rows → R × Fin n`. The proof uses two results from other modules:

- `rationalOrbital` (module `Langlands.Endoscopy.Tempered.RationalOrbitalProof`),
  the proof of `RationalOrbitalStatement`: under `RationalOrbitData` for a full
  point \(\delta\) and small points \(p_x\), one has
  \(O^\theta_\delta(f)=\sum_x O^{\sigma}_{p_x}(f\circ e)\);
- `ComponentOrbital.exists_quotient_lift` (module
  `Langlands.Endoscopy.Tempered.ComponentOrbital`): a continuous compactly
  supported function on \(D'\backslash G\), for a closed subgroup \(D'\) with a
  right-invariant measure finite on compacts and positive on opens, is the
  \(D'\)-average of a continuous compactly supported function on \(G\).

## Each full orbital integral is a distribution

The private lemma `orbitLinear` takes a full point \(\delta\), a
`LeviOrbitMeasure` \(Q\) at \(\delta\) and the hypothesis that the orbit map
\(\psi:D'\backslash G\to G\), \(D'x\mapsto x^{-1}\delta\,\theta(x)\), is a
closed embedding, where \(D'\) is the twisted centralizer of \(\delta\). The
subgroup \(D'\) is closed, being the equalizer of the continuous map
\(x\mapsto x^{-1}\delta\,\theta(x)\) and the constant \(\delta\). For a
Schwartz–Bruhat test \(f\) on \(G\), the function \(f\circ\psi\) is continuous
and, since \(\psi\) is a closed embedding, compactly supported. By
`ComponentOrbital.exists_quotient_lift` applied to the centralizer measure
`Q.center` it is the \(D'\)-average of a continuous compactly supported \(F\) on
\(G\), and the field `averaging_integrable` of `Q.compatible`, the
compatibility of `Q.quotient` with \(\nu\) and `Q.center`, makes this average
integrable for `Q.quotient`. Hence \(f\mapsto\int f(\psi(q))\,dQ.\mathrm{quotient}(q)\) is
additive and \(\mathbb C\)-homogeneous, so it is a `Distribution G`. Its value
at \(f\) is `twistedOrbitalIntegral θ δ Q.quotient f`, since the twisted orbit
function of \(f\) agrees with \(f\circ\psi\) at every coset.

## Construction of the distribution

For each \(r\in R\) the decomposition `C.fiber (r, 0)`, which exists because
\(n>0\), supplies the closed orbit embedding at \(\delta_r\) (its field
`orbit`), and `C.full` the continuity of \(\theta\). `orbitLinear` gives a
distribution \(A_r\) with \(A_r(f)=O^\theta_{\delta_r}(f)\). Put
\(A=\sum_r d_r A_r\). Then \(A(f)=\sum_r d_r O^\theta_{\delta_r}(f)=D(f)\)
directly from the definition of `FullOrbitForm.value`.

## The covering identity

For a test \(f\) on \(G\) and a row \(x=(l,(s_i)_i)\) put
\[
 \mathrm{row}_f(x)=w_l\Big(\prod_i O.\mathrm{weight}_i(\gamma_{l,i},s_i)\Big)
 O^{\sigma}_{p_x}(f\circ e),\qquad p_x=(O.\mathrm{point}_i(\gamma_{l,i},s_i))_i ,
\]
the orbital integral being taken with the tuple measure
`O.atTuple (γ l) s`. The proof shows
\[
 n\,A(f)=\sum_x \mathrm{row}_f(x).
\]
Group the rows by their value \(y=(r,j)\) under `tag`
(`Fintype.sum_fiberwise`). On the fiber over \(y\) the field `weights` gives
\(w_l\prod_i O.\mathrm{weight}_i(\gamma_{l,i},s_i)=d_r\), so the fiber sum is
\(d_r\sum_x O^{\sigma}_{p_x}(f\circ e)\). The field `fiber y` is
`RationalOrbitData` for \(\delta_r\) and the points of that fiber; with the
closed embedding `C.closed`, the measure identity `C.haar`
(\(\prod_i\mu_i=e^*\nu\)), the continuity of both twists and the
intertwining `C.twist`, `rationalOrbital` turns the remaining sum into
\(O^\theta_{\delta_r}(f)\). Summing over \(j\in\mathrm{Fin}(n)\) gives \(n\)
equal terms for each \(r\) (`Fintype.sum_prod_type`), and summing over \(r\)
gives \(n\,D(f)=n\,A(f)\).

## Dependence on the restriction and the multiplicity formula

The right side of the covering identity uses \(f\) only through \(f\circ e\).
If \(f\circ e=h\circ e\) for two tests on \(G\), the two right sides coincide,
so \(n\,A(f)=n\,A(h)\), and cancelling the nonzero complex number \(n\) gives
\(A(f)=A(h)\).

If \(f\circ e=h\) for a test \(h\) on \(L\), replace \(f\circ e\) by \(h\) in
every row and split the sum over `Rows γ`, a sigma type over \(l\in K\), by
\(l\) (`Fintype.sum_sigma`). Factoring \(w_l\) out of the inner sum leaves the
definition of `O.productSum (γ l) h`, so the total is
\(\sum_l w_l\,O.\mathrm{productSum}(\gamma_l,h)\), which is
`orbitAverage γ w (fun y => O.productSum y h)` by the definition of
`orbitAverage`. This is the asserted identity
\(n\,A(f)=\sum_l w_l\,O.\mathrm{productSum}(\gamma_l,h)\).
