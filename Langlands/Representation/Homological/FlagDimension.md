# From flag lengths to projective dimension

`Langlands.SmoothRep.Flag.dimension` combines exactness from `FlagContraction` and projectivity from `FlagProjective`. The argument is an internal application of dimension shifting in an abelian category. Assume that a Hausdorff totally disconnected topological group acts on a nonempty join semilattice with contraction $\delta$, preserving `Near δ` and with compact open vertex stabilizers. Suppose $b$ bounds the number of vertices in every strict flag.

Write $C_n$ for `term` with $n$ vertices and coefficients in the given smooth representation $A$, and $Z_n$ for `cycles`, defined by the vanishing of the ambient list boundary. The boundary respects the action, preserves strictness while decreasing positive length, and squares to zero. Restricting its codomain and using the cycle inclusion gives `sequence` of the form

$$
 0\longrightarrow Z_{n+1}\longrightarrow C_{n+1}
   \xrightarrow{d} Z_n\longrightarrow 0.
$$

For `sequence_exact` the faithful exact functor to complex modules reduces middle exactness to equality of range and kernel, which holds by the definition of cycles. The inclusion is injective. The filling theorem `Shrink.exact` supplies surjectivity of the last map, proving `shortExact`. The singleton at the empty list gives an isomorphism $A\cong Z_0$ since all length-zero chains are supported at that list and have zero boundary.

The Lean induction proves $\operatorname{pd} Z_n<i$ whenever $b<n+i$. For $i=0$, every chain at length $n$ has empty support, so $Z_n$ is zero. In the successor step, $C_{n+1}$ is projective. Applying `ShortComplex.ShortExact.hasProjectiveDimensionLT_X₃` to the sequence with the induction bound for $Z_{n+1}$ yields the desired bound for $Z_n$. Taking $i=b+1$ and $n=0$ and transporting across the isomorphism gives `HasProjectiveDimensionLE A b`. The use of the vertex count as a bound allows slack.
