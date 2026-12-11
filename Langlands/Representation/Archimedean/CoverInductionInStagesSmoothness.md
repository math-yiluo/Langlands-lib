# Smoothness of the induction-in-stages map

Consider an intertwiner from the smooth normalized minimal induction
on the lifted Levi to the inducing Banach space. Assume it is bounded
by the supremum norms of finitely many full right derivative words
restricted to the lifted Levi's maximal compact. At each ambient
group element, apply the intertwiner to the translated Levi restriction.

The compact right derivative words form a tuple in a finite product of
spaces of continuous functions. The intertwiner extends to the closure
of the range of this tuple. The translated right word formula
differentiates each coordinate of the tuple in the supremum norm.
Difference quotients show that every resulting word derivative lies in
the closed range. The general lemma `exists_derivatives_of_bounded_composition`
applies the extended map to these derivatives to supply smoothness
witnesses. The bound of the extension gives
`refinedLeviSectionQuotient_smooth_bound`, with each induced derivative
controlled by the norm of the differentiated tuple.

`coverInducedSectionRightWordAlong` takes a linear right derivative
coordinate by pulling back the resulting continuous function. Taking
the inclusion of the lifted maximal compact gives
`coverInducedSectionRightWord`.

`refinedLeviInducedMap` combines this smoothness with the normalized
parabolic transformation law. This is the smooth-section map in double
induction in Bernstein–Krötz, §11.3, proof of Theorem 11.5.
