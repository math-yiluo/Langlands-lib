# Matching twisted traces from regular parameter values

`RegularSlicesStatement` gives a sufficient condition for the single-block matching used toward Mœglin–Waldspurger, vol. 1, IV.3.4 (2), p. 461. It is motivated by Delorme–Mezo, *A twisted invariant Paley–Wiener theorem for real reductive groups*, §8.1, Lemma 9 and §§8.3–5. The use of closure and holomorphic uniqueness below is a derived variant of the extension and matching argument.

Let $B$ be a twisted inducing block with finite abelian parameter symmetry group $R$, phase $c$ and shift $d$. For each $r\in R$, `SliceBlock.Samples` gives a `SliceChart` for the slice and a set of sampled points inside that slice. The chart supplies a real-part-stable complex subspace $D_r$, a reflection action, an orbit kernel, polynomial lifting for the slice subgroup and containment of the positive-radius invariant extensions in the scalar space. Translation by $s\in R$ from slice $r$ to slice $r+d(s)$ must be holomorphic in the charts.

Two closure conditions specify where simultaneous intertwiners are required. For each element of the slice subgroup, the set of pairs of sampled points related by it and admitting similarity must project in the source chart to a set whose closure contains every imaginary point of $D_r$. The same condition applies for each translation $s$, with `TransportAt` requiring a continuous linear equivalence $U$ such that for every twisted point $\gamma$,

$$U\widetilde\pi_{r,x}(\gamma)=c(s)\widetilde\pi_{r+d(s),s+x}(\gamma)U.$$

There is no continuity condition on the choice of intertwiners.

Fix a test $f$ and a Paley–Wiener family $F$ over finitely many Levis. `Samples.Expands` requires that on the samples of each slice the trace of $f$ agree with some element of `PW.Levi.Characters.restrictions` of $F$. Thus it suffices to give a finite sum of affine isometric pullbacks of evaluations against Levi distributions, with the real-part norm preserved.

Then the sampled traces admit a compatible family on the slices, in the sense of `TwistedSlices.Compatible`. For a left invariant measure and with `HasMatrixType` for every character of $R$, a single test with left types among the selected types of the block matches all the sampled traces of $f$. No agreement with the original trace away from the samples is asserted.
