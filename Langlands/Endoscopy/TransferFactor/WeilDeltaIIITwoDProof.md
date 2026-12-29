# The inverse χ-data comparison

`Weil.deltaIIITwoDComparison` proves
[`Weil.DeltaIIITwoDComparisonStatement`](WeilNormalizationStatements.md)
for standard endoscopy and quasi-split $G$ over a nonarchimedean local field.
Fix `Weil.IsQuasiSplitTransferData` and a strongly regular $\gamma_G$.
Both `c` and `c.invChi` must be admissible for the same pair $(\gamma_H,\gamma_G)$.

Kottwitz and Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer* (2012), p. 12, (5.1.1)–(5.1.2), define the renormalized
term by inverting the classical pairing evaluated at the inverse χ-data.
Write $b=\Delta_{II}(\chi)$, $k=\Delta_{III_2}(\chi)$ and
$k'=\Delta_{III_2}(\chi^{-1})$. Then [`deltaIIITwoD`](Whittaker.md)
has complex value $(k')^{-1}$.

The lemma `deltaII_inv` distributes inversion over the product of Galois
orbits in [`deltaII`](Toral.md). At a nonzero argument each character value
is inverted. At zero both extensions by zero agree since $0^{-1}=0$ in Lean.
Thus `choiceDeltaII c.invChi` equals $b^{-1}$.

Apply [`Weil.deltaZeroIndependence`](WeilRelativeIndependence.md) to the two
choices. Inverting the χ-data leaves $i=\Delta_I$, $j=\Delta_{III_1}$ and
$d=\Delta_{IV}$ unchanged, giving
$$
i b j k d = i b^{-1} j k' d.
$$
The proof uses the trivial absolute value for $d$ because both independence
and [nonvanishing](QuasiSplitPartNonzero.md) hold for every absolute value.
Specifically, `deltaQuasiSplitPart_ne_zero` gives $i b k d\ne 0$, so both
$d$ and $b$ are nonzero. The two Tate–Nakayama factors $i,j$ and the pairing
value $k'$ are units. The lemma `cancel_common` first cancels $d$ and then
$ij$ to get $bk=b^{-1}k'$. Substitution gives the claimed identity
$$
b\Delta_{III_2,D}\,(bk) = b(k')^{-1}\,(b^{-1}k')=1.
$$
