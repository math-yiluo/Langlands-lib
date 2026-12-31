# Inverting the χ-data at infinity

`Arch.Weil.deltaIIITwoDComparison` proves
[`DeltaIIITwoDComparisonStatement`](ArchNormalizationStatements.md).
For fixed quasi-split Weil transfer data and strongly regular $\gamma_G$,
assume both $c$ and `c.invChi` are admissible choices for the same pair.
The latter inverts the root characters and their Weil counterparts.
Write $b=\Delta_{II}(c)$, $k=\Delta_{III_2}(c)$ and
$k'=\Delta_{III_2}(c.\mathrm{invChi})$.
By Kottwitz and Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer* (2012), §5.1, (5.1.1)–(5.1.2), p. 12 of
`kottwitz-shelstad-1201-5658-v1-pdf`, the renormalized term is $(k')^{-1}$.

As in [the nonarchimedean calculation](WeilDeltaIIITwoDProof.md),
`deltaII_inv` takes inversion through the finite orbit product. At a
zero argument both values of `chiValue` are zero. At any other argument
the values are inverse units. Thus $\Delta_{II}(c.\mathrm{invChi})=b^{-1}$.

Both [choice independence](ArchIndependenceReduction.md) and
[nonvanishing](ArchQuasiSplitNonzero.md) apply to every absolute value,
so the proof uses the trivial one for this auxiliary calculation. With
$i=\Delta_I$, $j=\Delta_{III_1}$ and $d=\Delta_{IV}$ unchanged, they give
$$ibjkd=ib^{-1}jk'd,\qquad ibkd\ne 0.$$
In `cancel_common`, cancelling $d$ and the units $i,j$ gives
$bk=b^{-1}k'$. Since $b\ne0$ and $k'$ is a unit, this yields
$$ (b(k')^{-1})(bk)=(bb^{-1})((k')^{-1}k')=1. $$
