# The inducing occurrence under the Aubert swap

`JacquetSwap.occ` is the tempered occurrence at the original key of an assigned `PacketTable.AubertRow`. Starting from a realized co-tempered inducing occurrence, it uses the inverse of the assignment of packet occurrences. This fixes a choice of occurrence even if several have the same label.

The input `JacquetSwap R L` relates the packet realization `R` to the labeling `L` used by `tableSpectrum`. It requires an Aubert row and its assignment, good parity at the tempered key, a bijection of individual blocks carrying the stated Weil labels and lengths, and compatibility with the generator classes under the quotient isomorphism. The Weil labels embed in the space of infinitesimal classes. The relevant classes are self-dual and are the middle classes of the odd weight strings.

`param` transports the finite multiset using the block bijection. With the common parity of lengths over each label, `values` gives

$$p_0(b,n)=\operatorname{correction}(\phi_0,b,n)\,\texttt{TableOcc.gen}(L,\texttt{occ},b,n)$$

on the support of $\phi_0$. Indeed `overlapCharacter_eq_correction` computes the overlap character on each generator. The embedding of Weil labels preserves the number of blocks over the same base, with multiplicity. The assigned pairing is the product of the overlap character with the old pairing. Its evaluation uses compatibility of the generators. Finally the proof takes the preimage of the particular block chosen in `TableOcc.gen`, so it applies to coincident labels as well. `TableOcc.gen_sq` uses that the generator has order dividing two and that the default value off the support is one.

This translates the character relation of Lemma 7.1.2 into the packet table coordinates used for the Jacquet calculations of §§7.4–7.5 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3. The construction uses the assignment as a hypothesis. It does not infer assignment from the parameter swap alone.
