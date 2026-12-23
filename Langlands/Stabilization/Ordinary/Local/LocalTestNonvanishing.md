# Nonvanishing of tests on a component

`LocalTestNonvanishingStatement` says that if any test is nonzero at one
point of a component, then every point of that component has a test
nonzero there. The place, component, compact subgroup and central character
stay fixed. There is no assertion that the test space on each component
is nonzero.

This is an internal lemma for detecting local orbital germs on the regular
set, motivated by Arthur, *A stable trace formula III*, §3, pp. 31 and
36–38. The domination argument in `OrbitalTranslateBoundStatement` needs
pointwise nonvanishing. A component on which every test vanishes contributes
zero. On the others, translating a given test solves the problem at finite
places. At infinite places one can recover two-sided compact finiteness by
averaging a translate against a continuous weight with finite translation
span. Such weights detect continuous functions on a compact group.
