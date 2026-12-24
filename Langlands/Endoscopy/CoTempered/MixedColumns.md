# Standard characters at the split endpoint

`MixedColumnsStatement` isolates a step in the use of the tempered inductions in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.6, pp. 132–137. Write $d=2x+1\ge 2$ and $b$ for the cuspidal label. For the stripped tempered member $\sigma$, let $\phi$ be its multiset of blocks. The full pair adds two copies of $(b,d)$. The standard induction on a constituent of this pair adds the weights of the strings of lengths $d$ and $d-2$. The resulting tempered parameter should therefore be

$$\phi+3[(b,d)]+[(b,d-2)],$$

where the last term is omitted for $d=2$.

`MixedColumns.Families` supplies the two comparisons of standard characters with the induction operator, a marked occurrence in each source packet, the relation between the two groups, and the infinitesimal weights and tempered packet coverage on the upper group. Each `MixedHead.Family` already includes the simple head with multiplicity one, injectivity of the list of heads, and temperedness of other constituents. `MixedColumns.Inductions` records the weight bound, splitting, exchange and opposite identities, preservation of temperedness by full induction, the inner quotient comparison, and the two assertions about maps into the negative induction.

Given these data, the reading of fibers in a fixed family, and the placement rule for two Jacquet steps, the conclusion constructs `MixedComponentEndpointRow.Data` for the lower standard quotient. In particular it identifies the parameter of every constituent left after removing the upper head and localizes the groups needed for temperedness. The character comparisons, infinitesimal character calculation, and induction and reciprocity hypotheses remain inputs.
