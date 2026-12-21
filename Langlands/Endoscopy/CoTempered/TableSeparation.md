# Separation of tempered occurrences within a classical family

`TableSeparationStatement` compares two occurrences at good tempered keys of a packet table. It is an internal step for iterated induction on the tempered packet in the setting of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Lemma 7.2.2(1), pp. 122–123.

Assume the two keys have the same classical family in the sense of `Index.SameFamily`. Require presentations of both keys, a block catalog recognizing equality by traces, and `TemperedBlockLabels` for both in common Weil coordinates with one embedding of the labels into the irreducible basis. If their multisets of Weil labels and Deligne lengths agree, the keys are equal. If in addition the pairing of the first packet is injective and the values of the two occurrences agree on every generator recorded by the common multiset, the occurrences are equal.

The family condition retains the discriminant or quadratic extension when applicable. It also distinguishes families with the same standard degree, including the case of an empty multiset where there are no generator values to test.
