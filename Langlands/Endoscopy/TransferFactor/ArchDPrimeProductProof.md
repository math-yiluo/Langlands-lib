# The unnormalized product at an infinite place

`Arch.Weil.deltaZeroDPrimeProduct` proves
[`DeltaZeroDPrimeProductStatement`](ArchNormalizationStatements.md),
the cancellation underlying Kottwitz and Shelstad, *On splitting
invariants and sign conventions in endoscopic transfer* (2012), §5.5.

Take quasi-split transfer data for $D$ and an inverse datum $D'$. At the
same pair with strongly regular $G$-point, assume $c$ and `c.invChi` are
admissible for $D$ and $c'$ is admissible for $D'$. Write
$i=\Delta_I$, $b=\Delta_{II}$, $j=\Delta_{III_1}$,
$k=\Delta_{III_2}$, $k_D=\Delta_{III_2,D}$ and $d=\Delta_{IV}$, all at $c$.
Both products use the same absolute value.

The [inverse datum formula](ArchInverseDatumProof.md) expresses the prime
factor at $c'$ in terms of $c$. The lemma `product` then rearranges the
factors in $\mathbb C$ as
$$
\begin{aligned}
\Delta_{D,0}(D,c)\Delta_0(D',c')
 &= (i b j k_D d)(i^{-1} b j^{-1} k d) \\
 &= (i i^{-1})(j j^{-1})(b k_D)(b k)d^2.
\end{aligned}
$$
The first two parentheses equal one because $i,j$ are units. The
[inverse χ-data comparison](ArchDeltaIIITwoDProof.md) gives
$(b k_D)(b k)=1$, leaving $\Delta_{IV}(c)^2$.
