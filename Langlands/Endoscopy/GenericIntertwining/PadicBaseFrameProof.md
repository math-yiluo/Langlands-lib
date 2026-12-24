# Transport of the cocharacters and the lift defect

`padicBaseFrame` proves `PadicBaseFrameStatement` for the p-adic application of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Proposition 1.7.2 and Appendix A.6, Lemma A.6.1. The real and complex cases are separate.

Precompose each realized cocharacter with the units map of the bottom-field isomorphism. The matrix identity follows from the composite algebra map. Connectedness and commutation hold pointwise, and the units map sends $-1$ to $-1$, preserving centrality in the full Levi. This gives `PadicClassical.baseFrame`.

The new frame may choose different witnesses. `PadicClassical.base_eval` compares their matrices with those of the original cocharacters after precomposition. Faithfulness gives equality in the Levi. Specializing to $-1$ leaves the discrepancy in a lift product unchanged, so its inverse identity transfers with the same cocharacter and product. Finally, both ring maps into the splitting field send $-1$ to $-1$. This identifies the block matrix tests, the only part of `GLBlocks.Occurs` that uses the choice of base field presentation.
