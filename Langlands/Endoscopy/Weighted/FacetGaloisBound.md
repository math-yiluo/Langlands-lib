# Galois transport of geometric Lie filtrations

For a chart \(C\), `Chart.GaloisStable v` means that every absolute Galois
element preserves the geometric Lie filtration `C.splitBound v d` at every
rational depth \(d\). The vectors range over the whole Lie algebra over the
separable closure. This criterion derives from the normalizer action of
Waldspurger C §§1.1–1.5 and the split bounds of E §§2.1–2.3, in the
coordinates of `FacetChart` and `FacetBase`.

Suppose `hC : C.Realizes t`. For an absolute Galois element \(\sigma\)
realizing a tame operator \(\tau\), `Chart.Realizes.splitBound_smul_iff`
proves that \(\sigma\) carries the filtration at \(v\) to the filtration
at \(w\) exactly when
\[
  w(\alpha_{\tau a}) + s_{\tau,a} = v(\alpha_a)
  \qquad (a\in R),
\]
where \(\tau a\) is `t.index τ a` and \(s_{\tau,a}\) is `t.shift τ a`.

The inverse expansion of a root vector is a single coordinate of value
one. Its depth is therefore \(v(\alpha_a)\). The multiplier has nonzero
residue in the specified graded piece, so its valuation is exactly
\(s_{\tau,a}\). Testing the transported bounds on that vector at both
thresholds gives the displayed equality. Conversely the toral coordinates
transform by the inverse change of characters followed by \(\sigma\),
which preserves valuations. By `Denominator.rootCoord_smul`, each root
coordinate changes valuation by \(s_{\tau,a}\), exactly the change of
its lower bound. Reindexing both families of inequalities proves the
filtration comparison.

Taking \(w=v\) and using the two realization lemmas in `WeightImage` gives
`Chart.Realizes.position_iff`, the equivalence of `t.Position v` with
`C.GaloisStable v`. Independently, `Chart.splitBound_eq_iff` identifies
equality of two filtrations in the same chart with equality on all roots.
This allows arbitrary displacements in the common kernel of the roots.
For an empty root set every position gives the same filtration.
