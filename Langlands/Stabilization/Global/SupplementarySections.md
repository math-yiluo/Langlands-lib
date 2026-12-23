# Realizing an orbit entry with additional local trace conditions

`SupplementarySectionsStatement` is a simultaneous selection lemma for Arthur, *The endoscopic classification of representations*, §3.5, pp. 158–159, (3.5.7)–(3.5.8), and pp. 161–164, (3.5.10)–(3.5.12). Its intended unitary application is Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, Proposition 4.3.9, pp. 99–100, (4.3.31). On p. 164 Arthur selects an outer orbit in the character expansion and observes what happens to the supplementary sum on the same test. The local factor of the test therefore matters even for triples omitted from the character expansion being evaluated.

## At one place

In the notation of `HeckeLocal`, fix an orbit $o$. `LocalFamily.Expansion.Rows.Selects` takes a bound on the left and right compact types. For any finite lists of character indices and triple occurrences, a single local compatible family at that bound must have the following values.

* At every listed character $l$, the value is the entry $\sum_{a\in T_l,\ o_a=o} n(l,a)\gamma(a)$.
* The descended lifted trace at each listed occurrence $a$ is $1$ if $o_a=o$ and $0$ otherwise.

The first conclusion gives such a bound from local finite interpolation, bounded sections and the character expansion. As in `HeckeLocal`, the scalar $\gamma(a)$ belongs to the character expansion. The individual lifted traces are normalized before applying this scalar.

## On a product

For a localization `K` of a positive expansion as in `HeckeProductRows`, fix a tuple of local orbits. Assume the global Hecke bound on the expansion, `K.Inputs` and `K.ProductRows`. Then a single family bound suffices for arbitrary finite lists of unramified indices and arbitrary finite lists of extra occurrences at each place. `Localization.Selects` requires a product of local compatible families with the specified trace values at each place, together with its assembled global family. That global family realizes the weighted row at **every** global index, including zero for the ramified indices, and the unweighted product entry on the given finite list.

This result uses the support and assembly assertions of `K.ProductRows`. The trace Paley–Wiener and transfer inputs in `Sections` and `Interpolates`, the tensor product description, and identification of supplementary triples with local occurrences are separate from the selection lemma.
