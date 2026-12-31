# CM Hecke character prescription at nonsplit places

`LateCMPrescriptionStatement` is an arithmetic step for the unitary lines in Mok, *Endoscopic classification of representations of quasi-split unitary groups*, Proposition 8.3.1(ii), p. 237. It combines the idelic prescription of `LateCMSeedStatement` with the open subgroup argument of `LateCMExtensionStatement`.

Let \(E/K\) be a totally imaginary quadratic extension of a totally real field. Let \(\eta\) be a Hecke character of \(K\) trivial on the norm from \(E\) and unramified outside a finite set \(S\) of nonsplit finite places. At every place over \(S\) prescribe a continuous local character \(\rho_p\) and on the full archimedean factor prescribe a continuous character \(\gamma\). Require their restrictions to be the corresponding components of \(\eta\).

There is a conjugate-inverse Hecke character of \(E\) restricting to \(\eta\), with the full prescribed finite components and unramified elsewhere. For any chosen infinite place \(\tau\) one can take its infinite character to be
\[
 \gamma(z) A_\tau(z)^b \prod_t A_t(z)^{N r_t},
 \qquad A_t(z)=z_t/\overline{z_t},
\]
where \(N\) is the order of the torsion units of \(E\), \(b\) is a fixed nonnegative integer and the \(r_t\) are arbitrary integers. The correction is trivial on the included base ideles because they are fixed by conjugation. Triviality on the norm is what makes the resulting character conjugate-inverse. This result assumes local compatibility, including at ramified primes.
