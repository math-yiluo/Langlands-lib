# Connected Aubert models on rational points

`LocalGroup.RationalChart k` consists of a connected reductive group scheme $G$ over a field $k$, a maximal split torus $i:T\to G$, and a generic cocharacter $\nu$. For $k$ a nonarchimedean local field and a Haar measure on $G(k)$, `group` takes the canonical point topology, Borel measurable space, that measure and the whole group as distinguished subgroup. The carriers of the smooth representations are in universe `max (u+1) v` where `u` is the universe of the field. A finite enumeration supplies the order needed for the complex.

The application to local packet labels is an internal construction motivated by Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §4.4, pp. 88–89 and §5.4, pp. 102–103. It uses the connected Aubert results on rational points and the geometric ranks of standard Levi subgroups.

## Geometric exponents

Write $S$ for the actual simple relative roots and $r$ for the split rank of $T$. `centerRank` is $r-|S|$. For $I\subseteq S$, `exponent_eq` proves
$$
 (r-|S|)+(|S|-|I|)=\operatorname{rank} X_k^*(M_I).
$$
Indeed, `standardLeviCentralDirections` gives $|S|\le r$ by the annihilator dimension at the full set. Taking the image of $I$ in the character lattice preserves cardinality. `standardLeviSplitComponentStatement` gives a split component of the represented standard Levi. The second part of `standardLeviCentralDirections` identifies its split rank with the rational character rank of $M_I$ and computes their common value as $r-|I|$. Natural subtraction therefore gives the displayed formula, also for the empty root system.

## Realization and comparison

`system` supplies `ConnectedSystem` with the rational standard parabolic, Levi and unipotent families. It uses the standard cocharacter, order and intersection theorems, closedness of the standard subgroups, the limit of compact subgroups for the unipotent radicals, and the rational Weyl comparison. Dynamic induction and Jacquet finite length give the finite-length hypotheses on these parabolics. The remaining representation inputs come from `rationalPointsFiniteLengthAdmissible`, `rationalCuspidalSeriesExistence`, `rationalSharpIrreducible`, `rationalSharpClassFormula` and `rationalInvolutivity`. Second countability of the rational group gives the regularity needed by the exact distribution character.

`models` uses the terminal cokernel at a cuspidal support of the chosen input representative. `rank_eq` computes the rank at that support. `inner_eq` writes the virtual distribution as a signed sum of the actual normalized induction–Jacquet characters over every standard index, with the rank of the corresponding represented Levi in each exponent. `computes` identifies it on all tests with the signed character of the terminal model. The other component has only the zero test.

`canonical_class` also gives the unadjusted `canonicalRationalAlternatingOperator` on the chosen representative of the input label. It uses the cardinality sign $(-1)^{|I|}$ and the class of the **chosen representative of the output label**. This follows from the connected class formula by the equivalence of that representative with the terminal cokernel. These constructions concern the actual rational point group. Transport along a separate topological group isomorphism and the disconnected case lie outside this module.
