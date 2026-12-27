# Transport before and after taking the modified limit

`PerturbationTransportLaws` gives a sufficient condition for the linear extension in Mœglin–Waldspurger, volume 1, II.1.5, pp. 194–196. It uses `PointMeasures` and the limits supplied by `PointFamily`.

Given `Alignment` and a Haar ratio at the row in question, the individual perturbed integrals eventually transform by `OrbitTransport.factor` simultaneously for all Levi indices and all tests. The same law holds for the resulting point forms. The ratio is read on the bottom neutral centralizer. The ambient integral uses its image in the ambient group with the measures specified by the perturbation data.

If such alignments exist for all conjugators in every row, every finite relation on the ordinary generators is preserved by the weighted forms. Thus the presentation needed to extend the point forms is equivalent to generation of each carried distribution by generators from the closure of its carrying set. This statement assumes chart compatibility and convergence, and leaves that geometric generation problem separate.
