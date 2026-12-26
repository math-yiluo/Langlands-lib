# The hyperspecial unit on a projected class

This is the orbital calculation of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§7.2–7.3, p. 387, using the central quotient reduction of §7.1. `HyperspecialUnitStatement` takes the group hypotheses of `HyperspecialDescentStatement` and a compact open subgroup $K$ in a second countable locally compact Hausdorff group $G$.

Write $\gamma=\pi\delta$, $I=\pi(C_H(\delta))$, and take $y$ in the projection of the geometric conjugacy class of $\delta$ on rational points upstairs. For a closed subgroup $J$ centralizing $y$, `TraceFormula.Local.conjugationOrbit` from [UntwistedSpecialization](../../TraceFormula/Local/UntwistedSpecialization.md) is the function on $J\backslash G$ whose value at $Jx$ is $f(x^{-1}yx)$. The equality `twistedCentralizer_id` identifies the two descriptions of the centralizer. This permits the use of a neutral centralizer. With the full centralizer the formula is the usual untwisted orbit integrand.

Use a quotient measure compatible with regular Haar measures $dg,dj$, with $dj$ also right invariant and $dg(K)=1$. If $y$ is rationally conjugate to $\gamma$, assume there is a conjugator $t$ with $t^{-1}yt=\gamma$, $J=tIt^{-1}$ and $dj(J\cap tKt^{-1})=1$. Thus the subgroup and the volume normalization are transported together.

For $f=\mathbf 1_K$ the integrand is integrable. Its integral equals one on the rational conjugacy class of $\gamma$ and zero elsewhere in the projected class. The hypotheses about integral conjugacy upstairs and central translations still require geometric verification when applying the calculation to a reductive model.
