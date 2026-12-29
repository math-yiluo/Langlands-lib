# Recognizing equal blocks across tempered keys

`InitialPairNamesStatement` compares labels before and after a pair of
blocks is added or removed. This is an internal step for the parameter
and sign comparisons of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Lemma 7.2.2 and §7.3, printed pp. 122–129.

Use a fixed embedding of the label set into the irreducible Weil classes.
Assume the rank is the dimension read from this embedding. Suppose the
catalog detects block equality by traces in common ground coordinates,
all keys have compatible Weil coordinates, and the [tempered block
labels](StarInitialRows.md) give the indicated traces at every tempered
key in every such chart.

Then `InitialPairNames.Names` holds. For any two tempered keys,
possibly of different degrees, a pair of positions has the same label
if and only if the catalog blocks agree. A block labeled $(b,d)$ has
dimension $\operatorname{rank}(b)d$. These conclusions concern the
good positions at the keys. They do not require packet occurrences.
