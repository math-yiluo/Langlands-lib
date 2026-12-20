# The two tensor presentations in case (a)

`JacquetExpansionStatement` gives the existence of `JacquetGamma.Expansion` for the two normalized gamma quotients of §7.4. It assumes `InitialTensorStatement`, `WeilSpectrumStatement`, `JacquetBlockStatement` and `SegmentZetaStatement`.

Let $C$ be the chosen chain with Weil label $a$, endpoints $d=2x+1$, $t=2y+1$, initial multiplicity $m$ and $k=(t-d)/2$. The two inputs $X,Y$ have the same GL length. The tempered blocks for $Y$ are `JacquetBlocks.residualA` applied to those of $X$. The character condition (4a) of Lemma 7.2.3 is needed to obtain this change by taking derivatives. It is unnecessary once the change is given.

`JacquetGamma.ModelsA` supplies `Family` presentations of the two factors at both ranks. The ordinary blocks for $Y$ form a multiset $\Delta$. The ordinary blocks for $X$ are `extendA C Δ`, obtained by adding

* $m-1$ pairs of singles at doubled centers $\pm(d-1)$ and
* one pair of Deligne length $k+1$ at doubled centers $\pm(d-1+k)$.

Both additions are on the line $a$. Thus the last pair has centers $\pm(x+y)/2$ and is counted even at $x=y$, when there are $m$ pairs of singles in total. The two presentations have the same residue cardinality and the same tensor spectra for each Weil label.

`JacquetGamma.Line` identifies the first tensor factor before conjugation and gives the assumptions of the Weil spectrum computation on the changed line. These are trivial Deligne actions, temperedness, conjugate self-duality and irreducibility on the Weil group. The equality of the two labels must detect equivalence of the unconjugated Weil representations by inverse matrices.

The conclusion provides the separate gamma factor identities of `JacquetGamma.Expansion`, including nonvanishing and the centered string quotients. It permits a scalar weight per unit of length as in `JacquetGamma.scale`. It does not establish the representation embeddings or construct the two parameter presentations.

The ordinary block changes are those of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7.4, pp. 129–131, and Corollary C.5.2, pp. 177–178. The tensor presentations and the separation of the epsilon values are derived from the formulas for `JacquetGamma.Family` and `JacquetGamma.scale`.
