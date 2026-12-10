# Differentiation on a Harris summand of the identity component

`harrisIdentityComponentSummandEmbedding` maps a stable summand of the compact-finite vectors
into the Harish-Chandra space of the restricted action on its Hilbert closure. The real Lie
action on the image agrees with the differentiated Harris action via the real tangent
comparison `harrisIdentityComponentRealDirection`.

The real tangent comparison uses the common ambient tangent vector and the inverse of
`harrisSimilitudeRealLieEquiv`. In the ambient algebra the exponentials on the
multiplier-one group and on the similitude group both come from the algebra exponential.
`harrisSimilitude_exp_eq_pointsExp` then identifies the restricted orbit along a
one-parameter subgroup with the orbit along `pointsExp` in the Harris representation.
The derivative given by `P.differentiates` takes values in the summand by Lie stability.
The subtype topology gives the same difference-quotient limit in the Hilbert closure.
By induction on a list of Lie algebra directions, all iterated derivatives agree with the
corresponding iterated actions on the summand. Continuity of the restricted action gives
continuity of each resulting orbit, as required by `smoothVectorsFrechet`.

For compact finiteness, the central character and `finitePart_harrisSimilitude_eq`
give finite-dimensional orbit spans for the ambient maximal compact. The maximal compact
of the multiplier-one identity component maps into the ambient maximal compact by the
matrix dagger criterion. The orbit span in the restricted representation therefore
injects into the ambient orbit span. Together with smoothness, this places the image of
the summand in the Harish-Chandra space. Uniqueness of the difference-quotient limit
then gives the intertwining identity on real directions.
