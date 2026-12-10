# The reverse operator for the outer pair

The split in Mœglin–Waldspurger §I.6.2 puts the outer square-integrable pair at
parameters \(s_0-(a+1)/2\) and \(s_1\). The pole equation puts the reversed pair
in the strict chamber. In that chamber `strictLanglandsQuotientImage` gives a
regular operator with image the irreducible head of its source.

`spehDiscretePairReverseOuterKernel` applies `linkedSegmentHeadKernel` to the
surjection onto that image. Its kernel is the kernel of the original
intertwiner. The source datum uses the complex twists of the two segment heads,
with the right segment first. The alignment in `SpehDiscretePairResidueAlignment`
identifies precedence and the replacement by the union and intersection in
common-twist coordinates. Twisting the cuspidal data is injective and preserves
unions and intersections of supports, so the kernel calculation applies after
the common twist. The result gives an equivalence with the induction of the
fully twisted replacement heads. The intersection is absent when its length
is zero.
