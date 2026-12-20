# Induction from the mixed residual packet

`MixedRealizationStatement` connects the transfer identity at the residual group to the induction argument in Lemma 7.6.1 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, pp. 132–135. This concerns the side on which the GL representation is tempered.

## Inducing data

In the application, `q` presents induction from the mixed packet and `p` presents induction from its tempered part. Write `N` and `L` for their decompositions, both realized by the operators `R` of the same packet table. For a tempered residual occurrence $j$, the family `F` gives the standard module $\Delta\rtimes\sigma_j$ and its simple head $Q_j$, with $\Delta=\Delta([-(x-1),x]_{\rho_1})$. The family `V` does the same at ambient rank. If $l$ indexes a summand $\tau_l$ of the inner induction $\pi_{\rm GL}\rtimes\sigma_j$, `L.matchOcc ⟨j,l⟩` selects the ambient tempered occurrence indexing $\Delta\rtimes\tau_l$. These descriptions explain the choices of modules in the application. The implication only requires the properties of the two specified families and the comparisons below.

Assume `MixedHeadStatement` and its hypotheses for `F`, including a transfer comparison `T` and tempered members at the diagonal key `d`. Assume also independence of the ambient characters. The data in `MixedRealization.Data` consist of the following.

* Partial parameter maps on irreducible classes, defined precisely on the tempered classes among admissible ones, with value `M.diagonal` on the transported diagonal packet.
* For each parameter $\phi$ of a tempered member of the mixed residual packet, one presentation on the same two groups with a realized decomposition and multiplicity-free target packet. The transported target labels have parameter `M.extend φ`. For every such residual member, there is a matching residual occurrence in that presentation, and the induced character equals the sum over its summands on every test. `TemperedInduction` uses the fixed ambient Haar measure for both sides.
* For each $Q_j$ in the residual packet, an equivariant surjection from $\bigoplus_l \Delta\rtimes\tau_l$ onto the actual induced representation from $Q_j$. `Surjection` specifies the maps on the individual summands and joint surjectivity. In the paper this map comes from commuting the GL factors, decomposing the inner induction and passing to the residual quotient.

## Conclusion

There exist `MixedInputs` for `M` and `MixedAubert.counts q N`. Here the tempered packet bound for the inner induction can use occurrence indices, since `L.matchOcc` is a bijection and `V.quotient` is injective on occurrences. In the comparison for a tempered member of the mixed packet, independence allows one to compare multiplicities by characters. The surjection and the realized splitting of the mixed induction supply the semisimple quotient in the non-tempered case.

For every $j$, the class $Q_j$ occurs once in the mixed residual packet and its pairing is the pairing at $j$ composed with `T.erase`. Every induced constituent from $Q_j$ occurs once in the mixed ambient packet and is the head indexed by `L.matchOcc ⟨j,l⟩` for some $l$. This last assertion identifies the inner occurrence needed in the pairing comparison of Lemma 7.6.2. The statement imposes no multiplicity-one conclusion on arbitrary members of an A-packet.
