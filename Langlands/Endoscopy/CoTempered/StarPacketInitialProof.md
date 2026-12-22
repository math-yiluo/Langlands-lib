# The conditional initial step of the scalar equation

`starPacketInitial` proves `StarPacketInitialStatement`, a conditional form of the initial case of (⋆) in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Corollary 6.5.2 and §§7.2–7.3, pp. 118–119 and 122–129.

The proof transports the decidable equality on the Weil labels to the classical instance by uniqueness. It supplies `arthurBlocks`, `tensorBlocks`, `blockGamma` and `blockLambda` to `initialOrdinaryCheck`. The shape of the Arthur parameter, the direct sum result and the Weil spectrum comparison remain explicit hypotheses.

* `Initial.Bases` and `Initial.Ordinary` provide the matrices for the factor comparison from the packet blocks and the decomposition of the ordinary parameter. `Initial.Parameters` uses the derivative criterion and recovery of the standard data to determine the twists. The quotient is identified on a punctured neighborhood before the extension at zero is evaluated.
* On the good-type branch, `Initial.SameTable` places the inducing and ambient occurrences on the same Jacquet table. `Initial.Packet` uses the top and previous derivatives, ordered opposite embeddings and the intermediate character calculation to determine the sign. The odd empty line has quotient one. The even case uses only the ambient character in the scalar equation.
* For the other type, `Initial.Scalar` uses the parity of the factors and the trivial character values at zero. `Initial.Assembly` combines the factor and character comparisons.

The theorem assumes the specified packet presentation, Jacquet data, compatibility of the ordinary row and, for good type, the data of `InitialSameTable`. It proves the implication from almost supercuspidality to `StarData.Equation` for the selected packet case. It does not construct these inputs from the classical groups.
