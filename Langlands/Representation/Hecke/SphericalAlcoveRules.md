# Alcove relations from support and panel indices

`Cosets` is the group data needed for the normalized alcove operators. It
specifies distinct double cosets indexed by the gallery, the identity coset,
and a common positive index $q$ for simple elements. Each simple double coset
together with $I$ must form a subgroup. For an increasing simple step the
product must be supported on the double coset of the endpoint.

The panel subgroup makes the simple operator $S$ self-adjoint, since its
support is stable under inversion. Scaling `doubleCoset_quadratic_of_subgroup`
by $1/q$ yields $S^2=1+cS$ for $c=\sqrt q-1/\sqrt q$. For an increasing
step the support condition and `massIndicator_mul` give $XS=dZ$ with $d>0$,
where $X,Z$ are the normalized operators at the start and end of the step.
Write $\tau$ for evaluation at one. By cyclicity,
$$
 d^2\tau(Z^*Z)=\tau((XS)^*XS)=\tau(X^*X)+cd\tau(X^*Z).
$$
The last term vanishes by orthogonality, and the diagonal pairings are the
same nonzero number. Thus $d=1$. This proves `Cosets.rules` using just the
simple indices. `Cosets.fixing` follows from the averaging identity for the
normalized operator, subtracting $c$ to get the positive scalar $1/\sqrt q$.
