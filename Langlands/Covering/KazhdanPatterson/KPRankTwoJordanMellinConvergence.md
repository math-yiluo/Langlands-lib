# Convergence of the truncated twisted Mellin integral

For a continuous compactly supported test $f$ satisfying
`JordanTranslationBound`, let $\chi$ be a continuous unitary idèle character
trivial on principal idèles and the real norm section, and nontrivial on
norm-one idèles. Then `tendsto_jordanTwistedMellin` proves convergence of

$$
\int_{\log|t|\ge -2r}|t|\chi(t) f(t)\,d^\times t
$$

as $r\to+\infty$. `jordanMellinValue` uses `limUnder` to denote this limit.

At each finite cutoff, the support of the integrand lies in a compact
idèle slice, and the norm-weighted measure is locally finite. Apply
`exists_jordanIdeleMeasure_logIntegral` with translation zero. Triviality
on the norm section leaves `jordanMellinDensity` restricted to $s\ge -2r$,
up to one positive Haar constant independent of $\chi$ and $f$.

With principal idèles of covolume one in the norm-one group,
`integrable_jordanMellinDensity` permits dominated convergence as the
cutoff recedes. `exists_jordanMellinLimit_integral` identifies the limit
as the same Haar constant times the integral of the density over the real
line. Absolute integrability here concerns the density after averaging
on norm-one idèles.
