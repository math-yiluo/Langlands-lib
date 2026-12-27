# Bounded pair comparison from the tempered packet hypothesis

`StarPairPacketStatement` constructs a bounded comparison for a repeated tempered block. This is a sufficient criterion for the pair step in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.5 and Appendix C, Theorem C.4.4(1). The comparison is available at any length $d\ge 2$ under the given hypotheses. There is no restriction on the multiplicity of the block in the base occurrence.

Cut the system at the standard degree of $G$ and assume `PacketInput` on that cut. Use the table at the extension of $G$ and an occurrence in the family of $G$. Assume injectivity of the occurrence code, field coordinates at all keys and tempered block labels with the given irreducible Weil basis. For the Jacquet data require segment attachment over a local field, ranks equal to Weil dimensions, the tower conditions, finite induction at the chosen block, support geometry for the indicated reflected action, and actual Jacquet coefficients.

For the full, two singly deleted and doubly deleted operators, require the four `PairDerivative` identities and nonzero columns of the doubly deleted operator on the full ambient irreducible spectrum. The packet conditions are the following.

* `Raise` supplies an in-range full presentation for every family source whose enlarged degree fits the cut, with the indicated inserted labels, compatible retained labels, good tempered fibers and actual induction multiplicities.
* `Short` gives the corresponding shortened data, with the identity column for the empty pair and the unweighted packet sum for a line above the split even group of degree zero.
* `TableJacquetData.PairTarget` supplies a full presentation at each family target containing at least two copies. At count two it also supplies a table Levi and a linear endpoint projection on the inducing data for that presentation.

The conclusion is the existence of `InitialBounded.Segment` on the family spectrum for this block. The operator identities and the local presentation, projection and geometry hypotheses are inputs. The cut bounds the packet comparisons, while the operators on irreducible classes retain their full domain.
