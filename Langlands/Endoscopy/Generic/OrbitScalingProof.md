# Square homogeneity on the left quotient

`Langlands.Endoscopy.Generic.orbitScaling` proves `OrbitScalingStatement`.
Write \(S=G_x\) and let \(\nu\) be the measure on \(S\backslash G\)
provided by `QuotientOrbital`. Its orbit map sends \(Sg\) to \(g^{-1}x\).
For a Schwartz–Bruhat test \(f\) write \(F_f(Sg)=f(g^{-1}x)\), so
\(D(f)=\int F_f\,d\nu\).

Fix \(t\in F^\times\). Take \(u\) and the automorphism
\(\alpha(g)=ugu^{-1}\) from `OrbitModulus`. The subgroup \(S\) is
closed as the equalizer of the continuous maps \(g\mapsto gx\) and
\(g\mapsto x\) into the Hausdorff space \(Y\). Thus \(S\) is locally
compact, and it inherits second countability from \(G\). The Haar
measures on both groups are regular. Since \(\alpha\) preserves \(S\),
it induces a homeomorphism \(\varphi\) of the left quotient.
`IsCompatible.map_quotientAutomorphism` and the assumed modulus identity give
\[
  \varphi_*\nu
    =\frac{\delta_S(\alpha|_S)}{\delta_G(\alpha)}\nu
    =|t|_F^d\nu,
\]
where \(\delta\) denotes `mulEquivHaarChar` and \(|t|_F\) denotes
`distribHaarChar F t`.

The actions commute, so \(ux=t^2x\) implies \(u^{-1}x=t^{-2}x\).
For right translation \(R_u\) on the quotient we have
\(R_u(\varphi(Sg))=S\alpha(g)u=Sug\). Hence
\[
  f(t^{-2}g^{-1}x)=f((ug)^{-1}x)=F_f(R_u(\varphi(Sg))).
\]
This identity explains why the **forward** pushforward occurs despite
inverse dilation in `scalarDilation`. Changing variables by \(\varphi\)
with `integral_map_equiv`, then using `integral_smul_measure` and the
right invariance of \(\nu\), gives
\[
  D(f(t^{-2}\,\cdot))
    =\int F_f\circ R_u\,d(\varphi_*\nu)
    =|t|_F^d\int F_f\,d\nu
    =|t|_F^d D(f).
\]
Casting the scalar to \(\mathbb C\) gives `dilationRadius t ^ d` as
required by `SquareHomogeneous`. The exponent comes from the supplied
modulus identity for this orbit.
