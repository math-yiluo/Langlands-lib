# The inducing occurrence in an assigned packet

`GoodPartSourceStatement` implements the passage from tempered induction to the good-part inducing representation at the beginning of the proof of AGIKMS, Lemma 7.1.1, pp. 119–120. It also applies to the ambient parameter, where the retained GL block may be of another type. It uses the [character comparison](GoodPartAubert.md) coming from §5.2 and Theorem 5.4.1.

Take two keys $x,y$ with $y$ obtained from $x$ by deleting pairs of other types. Fix a GL class $\gamma$ and a parabolic model $A$ for normalized induction from the group of $y$ to the group of $x$ with this GL factor. `InducesClass` at an occurrence $k$ of the packet of $y$ means that the actual representation $\gamma\rtimes\pi_k$ is isomorphic to the model of the indicated irreducible class.

`AubertInduction` records two assigned Aubert rows, the tempered subset condition at the larger source, a homomorphism preserving matching generators, and the weighted branching identity on the two tempered packets. Its `commute` field is the irreducible tempered induction and Aubert compatibility input. At each smaller tempered occurrence the induced class is a single irreducible $\sigma$ with multiplicity one, and induction of the dual label with $\gamma$ is equivalent to the model of the dual of $\sigma$. This hypothesis concerns the tempered labels prior to reindexing the assigned packets. The result does not establish the branching identity or this compatibility for arbitrary parabolic models.

Then every smaller occurrence induces an irreducible class. For **every** larger occurrence there is a unique smaller occurrence inducing its label. Whenever these representations are isomorphic, the corresponding characters have equal values on all matching good generators.
