# The smaller Levi in the connected centralizer

The Levi used for the Lie representatives in Waldspurger, *À propos du
lemme fondamental pondéré tordu*, §5.4, pp. 153–155, lies in the neutral
Levi centralizer, itself a Levi of the ambient connected centralizer.
`CommonTwists.Attached.Face` realizes the composite inclusion as the
Levi of a parabolic in that ambient connected centralizer.

`large_centralizer` uses `diagramCentralizerFace` on the simultaneous
models and changes the source by the corrected isomorphism. Let χ be
the resulting cocharacter and let τ be the cocharacter defining the
smaller standard face. The composite of τ with the large inclusion
centralizes χ. `Dynamic.exists_commuting_refinement` gives a cocharacter
whose centralizer is the intersection of their centralizers. Pulling
back the second centralizer along the monomorphic large inclusion gives
precisely the centralizer of τ. The image formula for this inverse image
therefore identifies the intersection with the image of the smaller
inclusion. `exists_face` applies `dynamicRelativeLevi` to this very map.

`Fits` expresses the further requirement that the integral model's torus
lie in the smaller subgroup. `fits_of_torus` deduces this from alignment
inside the neutral Levi centralizer, since the pinned torus centralizes
the defining cocharacter of the standard face. Given `Fits`,
`Face.toLevi` retains the chosen torus, the smaller group and the map
to the original Levi. The existence of an aligned choice of torus is
separate from the existence of the parabolic.
