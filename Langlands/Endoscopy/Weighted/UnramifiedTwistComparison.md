# Intersected hyperspecial subgroups under a change of twisted point

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2, 5.4,
pp. 150, 152–153, starts the unramified case with an integral twisted
point and retains the representatives whose targets can be made integral.
See also *L’endoscopie tordue n’est pas si tordue*, manuscript §5.11,
p. 71, for the hyperspecial subgroups of the resulting centralizers.
`UnramifiedTwistComparisonStatement` gives a model version of this
comparison for the group in which the change of point is made.

Work over a characteristic zero nonarchimedean local field with a connected
reductive group `G`, a reductive model `M` and `WaldspurgerGroupBound`.
Take `HyperspecialTwistData` with integral base η and a transporter y in
`twistLocus` with integral target ξ = yηy⁻¹. With the right conjugation
convention of `TwistedSpace`, this is `B.conj y⁻¹ T.base`. Let δ be a
ground-field automorphism acting on geometric points by the adjoint action
of ξ and j the inclusion of its connected fixed group H. The corresponding
objects for η are part of the data, with inclusion i of D.

The statement gives d in the image of D on geometric points such that
k = yd lies in the unramified unit group, still carries η to ξ and has
all defects σ(k)⁻¹k in the η-fixed centre. Conjugation by k is then realized
by a ground-field automorphism c extending to the model. An isomorphism
q from D to H satisfies j ∘ q = c ∘ i. Both centralizers have
`IsIntersectedModel` models, meaning reductive models with closed inclusions
and with the indicated inverse images of the ambient integral subgroups
on rational and unramified points. The same q extends to an isomorphism of
these models and maps both subgroups onto their counterparts.

For twists taken in the Levi, `G` here is that Levi. The central defects
allow descent of its inner automorphism. They need not be central in a
larger group containing it.
