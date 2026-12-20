# Weil indices from the quadratic algebra trace

`Langlands.Endoscopy.Tempered.traceCartan` proves `TraceCartanStatement`.
It uses the trace forms of [AGIKMS, Appendix D.5, pp. 191–192](https://arxiv.org/abs/2410.13504v3)
and the endoscopic comparison on pp. 193–195.

In $E=F[X]/(X^2-a)$ compute the algebra trace by taking the matrix trace
of left multiplication in the basis $1,X$. Both diagonal entries are
the real coordinate $r$ of $r+sX$. Consequently a trace-zero element is
exactly $sX$ since $2$ is invertible. `TraceCartan.coords` uses these
coordinates and their explicit inverse to identify the four toral blocks
with five families of scalar coordinates. For example,
$$
\operatorname{Tr}_{E/F}((r+sX)^2)/2=r^2+a s^2.
$$
Applying this to each coordinate in the trace pairing gives coefficients
$1,1,a,a,a/2$ on the five families. The proof uses `triangularWeil` to
remove the two opposite summands, then `CartanLines.diagonal_index` on the
toral part with the module topology. Grouping the resulting factors gives
`CartanLines.gammaProduct`.

The two endoscopic characters are of second degree because the polar forms
of their half diagonals are the given nondegenerate symmetric forms.
The additive homeomorphism and the equality of diagonals therefore allow
`weilIndex_comp_addEquiv` and `weilIndex_prod` to evaluate the primed index.
Cancel the nonzero denominator in the Whittaker comparison and use the
first conclusion of `classicalTate` for each central Tate product. The
multiplicativity of `gammaProduct` times `epsilonProduct` for the given
endoscopic pattern identifies numerator and denominator, and each is
nonzero by nonvanishing of the one-dimensional indices.
