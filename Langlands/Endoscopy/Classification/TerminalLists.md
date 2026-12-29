# Comparing terminal GL lists

For a presentation $p$ with terminal residual parameter, `TerminalList` counts the removed GL labels with multiplicity. In the exceptional split plane case it adds the single label of the retained pair once. The resulting multiset $M$ depends only on the ambient key $x$. For a self-dual label $b$,

$$M(b)=\left\lfloor \frac{\operatorname{mult}_x(b)}{2}\right\rfloor,$$

and all other counts vanish. Indeed `blocks_twice` counts two copies of the GL list. Outside the exception, each residual self-dual multiplicity is at most one. In the split plane the only residual multiplicity is two at the retained label. This proves `TerminalList.count` and uniqueness by multiset extensionality.

The internal classification `terminal_cases` also assumes `Presents` at every key and semisimplicity of the matrix representations of the full Arthur source. If the actual GL multisets agree, cancellation gives equal residual multisets and hence equal degrees within the same family. The residual indices agree. The two trace presentations and semisimple character rigidity then identify the parameter classes (`key_eq_of_blocks`). Matching equal labels with their multiplicities gives an equivalence of the positions. This is `Reordered` and imposes no compatibility on the operators or on the placement of the good slots.

Otherwise `PlaneChange` holds in one direction. If exactly one side retains a split plane, the other GL list includes its extra label. Cancellation leaves the latter residual multiset empty, so its group has split degree zero. If both sides retain a plane, the retained labels differ and adding the corresponding singleton on each side makes the lists agree as multisets. These statements describe the possible endpoint comparisons. They do not identify the induced representations.
