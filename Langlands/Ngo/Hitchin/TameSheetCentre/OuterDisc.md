# Extending an outer lift across the disc

Let $D=\operatorname{Spec} k[[t]]$ for an algebraically closed field $k$.
For a finite étale map $Y\to X$ and a map $D\to X$, `extend_outer_disc`
extends a given lift to $Y$ of a field point of $D$. It gives a lift of
the entire disc whose restriction is the specified field point in $Y$.

Pull the cover back to $D$. It is locally Noetherian, so the field point
factors by [ComponentDeck.mark](../ComponentDeck.md) through an open and
closed connected component. Its projection to $D$ is still finite étale.
The nonempty closed image contains the closed point of the local base by
specialization.

The complete local ring $k[[t]]$ is Henselian with residue field isomorphic
to $k$. Hence `exists_section_of_etale_of_isSepClosed` gives a section of
this component. The section is an open immersion by étaleness and a closed
immersion by separatedness. Its image fills the connected component, so
it is an isomorphism. Inverting the component projection and composing
with the inclusion gives a section of the pulled-back cover. The inverse
identity on the component recovers the original field point. Finally,
projecting to $Y$ gives the desired lift.
