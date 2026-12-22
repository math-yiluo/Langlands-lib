# Cuspidal labels in the initial Weyl integrals

For a datum Gram contour $C$ with coroot chart and real centre $u$, `HasLabelSupport` for labels $L$ and section $\varphi$ says that the compact average `averagedKernel` vanishes identically for each Weyl index $i$ such that

$$
 L(\tau_i(j))\ne L(j)\quad\text{for some }j,
 \qquad \tau_i=\texttt{weylOrder}(i).
$$

The vanishing holds for all height profiles and imaginary coordinates. For a cuspidal datum with a positive number of blocks and trivial split-centre actions over a number field with compact additive adele quotient, `exists_labelSupport` gives this property for `sourceLabels S` whenever the real centre has sufficiently large ordered gaps. A label records the rank and cuspidal isomorphism class. The conclusion concerns the initial planes in that region.

## Proof

By `hasPermutedSections` each permutation output on sufficiently separated planes gives a section of the permuted datum. The finite set of permutations admits a common upper bound for the thresholds. The permutation sending input slots to output slots is `weylSlot`, whose inverse is precisely $\tau_i$. By `weylOrder_size` its output has the original block sizes. After identifying the size functions, the class inequality at $j$ allows `inducingLeviPairingAt_zero` to be applied at each compact point.

The identities `datumSingletonChart_parameter`, `datumPermutationOperator_eq_pointIntertwiner` and `point_centrePoint` identify this pairing with the Levi factor on the initial plane. Thus the compact integral in `initialLeviAverage` is zero. The factorization `averagedKernel_eq` preserves this zero after insertion of the profile weights. The argument makes no assertion that an intertwining operator itself vanishes.
