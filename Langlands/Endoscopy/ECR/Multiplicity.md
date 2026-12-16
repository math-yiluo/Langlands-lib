# Multiplicities in the generator formula

[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Corollary 4.4.5](https://arxiv.org/abs/2410.13504v3) counts occurrences of $\rho\boxtimes S_a$ for all lengths $a$ in the tempered parameter. We compute this count on the side where the two copies of $\mathrm{SL}_2$ have been interchanged and the length is the Arthur dimension. The calculation concerns the packet defined by `WeilAubert.data`, given its representation-theoretic inputs and the specified Weil decomposition.

`WeilCatalog.bases` concatenates `baseSupport` over the multiset of blocks. `multiplicity` counts a fixed Weil class in the result. For each block of the decomposition, the singleton formula for `baseSupport` gives one occurrence, independent of length. The equivalences in `WeilDecomposition.paired` identify the first factors on the two sides of the paired part by conjugate duality. Thus for a fixed point $\rho$ the full count is

$$
m(\rho)=\#\{j\mid \rho_j=\rho\}+2m_{\rm bad}(\rho),
$$

where $j$ ranges over the good occurrences and $m_{\rm bad}$ counts in the chosen half of the paired part. The Lean equality `multiplicity_fixed` is in the natural numbers.

At the generator for $j$, `generator_full` gives correction $1$ for even length. For odd length the middle-weight computation gives $-(-1)^{m(\rho_j)}$ provided the number of even lengths among good occurrences with that first factor is even. Indeed those even lengths disappear from the middle count, and adding twice the paired count preserves the sign. `pairing_generator` assumes the good lengths over $\rho_j$ have the same parity as the chosen length. It then gives the new pairing as this correction times the old pairing, since at odd length the exceptional set is empty.
