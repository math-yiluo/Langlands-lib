# Embedding the fixed apartment by a Levi–Weyl element

`Langlands.Endoscopy.Weighted.Facet.LeviWeylEmbeddingStatement` isolates a one-field input to `LeadingChambersStatement`. This file states the assertion. Its mathematical origin is the conjugacy problem for split tori in the ambient Levi $M$ in the setting of `LeadingChambers`. The aligned chart gives the centralizer torus in a changed marking of the ambient group, and `Aligned.levi_apartment` gives the maximal apartment condition for the original chart of $M$. The desired comparison on the marked lattices is by the Weyl group of $M$.

Use a finite residue field and one local field with its frame and grading. Take the good characteristic and rank bounds, an inherited realization $Y$, a leading input $o$ with reduction $Z$, and a centralized realization $H$ for the strict subset $T=\mathrm{remainingRoots}(R,Z)\subsetneq R$. Require the two transports $t,u$ to preserve the given metric and to be admissible at their respective base points at depth zero. Assume alignment at $g$ for an ambient transport $s$ restricting to $u$ such that $s_\tau\circ t_\tau^{-1}$ belongs to $W_S=\mathrm{leviWeyl}(D,S)$ on characters for each tame operator $\tau$.

The assertion asks for a single $a\in W_S$ with both of the following properties.

* If $v\in$ `u.flat e ∅`, then $e^{-1}((e v)\circ a_{\mathbb Q}^{-1})\in$ `t.flat e ∅`. Here $a_{\mathbb Q}$ is the rational base change on characters. These flats are the fixed real cocharacter spaces of the two transports.
* For each $j\in T$ some $j'\in R$ satisfies $a(\alpha_j)=\alpha_{j'}$ on the integral character lattice.

The first condition supplies the map of apartments, which preserves norms by `Transport.Invariant.weyl` when $S\subseteq R$. Reflections in $S$ fix the flat of $S$ pointwise. The second condition permits labelling centralizer chambers by ambient root vectors even when the fixed apartment of the centralizer has smaller dimension. Both conditions on $a$ involve only the common data, so a choice made using one field serves for the other field as well.
