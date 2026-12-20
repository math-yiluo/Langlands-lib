# Tensor factors indexed by multisets

`InitialTensorStatement` describes the two monodromy products occurring in the calculation of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.3, pp. 126–127. The two inputs are L-parameters over the same Weil subgroup. Their base representations are trivial on the Deligne factor.

`InitialGLShape` gives the first parameter in a basis displaying the $n$ weights of one Arthur block with Deligne length one. Its Weil base includes any conjugation. `InitialFamilyShape` gives a block basis of the second parameter with multiset $\Delta$ of triples consisting of a class, a doubled twist and a positive Deligne length. Both conditions use actual intertwining matrices.

For these parameters the tensor monodromy factor is `initialDenominator` with the inertia-fixed spectra of the tensors of their Weil bases. For $\Delta=$ `initialStrings ψ`, each length $d$ of $\psi$ gives $d$ length-one blocks with descending doubled twists $d-1-2j$ for $0\le j<d$. The same monodromy factor then equals `initialNumerator`. Both equalities are pointwise for complex $s$.
