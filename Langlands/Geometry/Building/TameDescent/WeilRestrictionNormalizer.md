# Normalizer and Weyl actions under Weil evaluation

Let \(S\) be a split torus in the Weil restriction \(R_{l/k}(G)\). The
identification \(R_{l/k}(G)(k) \simeq G(l)\) restricts to an isomorphism of
the rational normalizers of \(S\) and its evaluated base change in \(G\).
It also identifies the rational centralizer subgroups. The Weyl actions on
characters and on real cocharacters commute with the corresponding
base-change maps.

The proof applies the Weil evaluation adjunction to the two sides of the
equation defining a normalizing automorphism. The commutation of
evaluation with inner automorphisms identifies the resulting equation
with the one over \(l\). Every automorphism of the split torus over \(l\)
descends to \(k\) by `IsSplitTorus.automorphism_baseChange_surjective`.
For the centralizer the torus automorphism is the identity. When the
embeddings are monomorphisms, uniqueness identifies the normalizing
automorphisms, and naturality of character and cocharacter base change
gives the action formulas.

These are group-scheme comparisons used in the normalized apartment
comparison for Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach*,
Proposition 9.11.1(1). The argument uses the evaluation adjunction
directly.
