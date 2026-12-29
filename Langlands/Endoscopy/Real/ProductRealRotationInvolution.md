# Extending oriented discrete series across the second component

Let $\alpha$ be an action of $\mathbb Z^\times$ on a real reductive group $G$. `UnitaryLift α π` is a continuous unitary action of $G\rtimes_\alpha\mathbb Z^\times$ on the space of $\pi$ whose restriction equals the original action. Its associated Hilbert representation is irreducible if $\pi$ is, since every invariant closed subspace is invariant on restriction.

`UnitaryLift.nonempty` takes a unitary intertwiner for the action of $-1$ on an irreducible unitary representation. It uses `indexTwoExtension` to obtain an extension together with an isometric equivalence on restriction. Transport by the inverse equivalence makes the actions agree exactly on $G$.

## Application to the compact Cartan

`Frame.MarkingAction` asks that $\alpha(-1)$ be continuous, smooth for the exponential atlas, preserve regular elements and act on the Cartan by signed permutations preserving its plane markings in the sense of `Frame.PreservesMarking`.

Assume the connected real points condition, a compact Cartan with preconnected subgroup, a positive system with independent frame forms, an orthogonal section matching discrete data with chamber, and the real rotation model and complex chart of `Frame.classCharacter_stable`. Assume also that the orthogonal section is stable and that the slice measure is Haar. Then `Frame.oriented_intertwiner` and `Frame.oriented_lift` give a unitary intertwiner and a unitary lift for the chosen representative of every oriented class.

Indeed `Frame.oriented_discreteTerm` uses the defining discrete series property of the representative and `classCharacter_spec`. The action of $-1$ is its own inverse. At a regular Cartan point the marking condition supplies a second Cartan point representing its image. The two character values agree by `Frame.classCharacter_stable`, which allows both parities of signed moves. Thus `DiscreteTerm.intertwiner` applies, followed by `UnitaryLift.nonempty`.

These deductions use ordinary characters. They leave the choice of lift open and impose no Whittaker normalization. The hypotheses on the action must be verified in a given realization.
