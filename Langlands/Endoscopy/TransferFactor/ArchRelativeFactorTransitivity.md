# Transitivity of the relative factor at infinity

`Arch.Weil.relativeFactorTransitivity` proves
[`RelativeFactorTransitivityStatement`](ArchRelativeStatements.md),
the quasi-split case of Langlands and Shelstad, *On the definition of
transfer factors* (1987), Lemma 4.1.A, p. 29 of
`langlands-shelstad-1987-definition-transfer-factors`.

Fix the Weil transfer data and the absolute value. Each of three given
relative values supplies its own choices at its two pairs. Strong
regularity of all three $G$-components permits
[choice independence](ArchIndependenceReduction.md) at each pair.
Thus the quotients in §3.7 may all use the same three products $D_i$.

For the middle pair, [`deltaQuasiSplitPart_ne_zero`](ArchQuasiSplitNonzero.md)
gives nonvanishing of the four-term product. Inserting the unit
$\Delta_{III_1}$ between $\Delta_{II}$ and $\Delta_{III_2}$ gives
$D_2\ne 0$. Cancelling this factor yields
$$r_{12}r_{23}=\frac{D_1}{D_2}\frac{D_2}{D_3}=\frac{D_1}{D_3}=r_{13}.$$
