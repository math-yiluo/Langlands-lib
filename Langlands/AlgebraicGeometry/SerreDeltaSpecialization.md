# Serre's delta under specialization

The last paragraph of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS 111 (2010), §5.1, p. 91, uses upper semicontinuity of the
spectral defect. `SerreDeltaSpecializationStatement` isolates the
specialization inequality for finite flat surjective covers of smooth
projective families of geometrically connected curves. The parameter
scheme is Noetherian. The cover is étale over an open dense in every
fibre of the smooth family, as specified by `IsGenericallyEtaleCurveCover`.
This includes the spectral family on the generically regular semisimple
base once these hypotheses are verified.

Choose geometric points with images \(a\leadsto b\) and choose a
normalization of each geometric fibre. The statement asserts
\(\delta_a\leq\delta_b\), where `serreDelta` is the dimension of global
sections of the additive normalization quotient over the respective
field. The fields can be unrelated. Taking equal images in both orders
also compares the values for any two choices over a given point.

This is the order condition needed together with constructibility to
obtain closed upper level sets. In particular the hypothesis does not
supply a simultaneous normalization along the specialization, since
such a normalization would force local constancy instead.
