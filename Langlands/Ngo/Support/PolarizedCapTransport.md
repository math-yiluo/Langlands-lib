# Transporting a cap model along a map of geometric points

`PolarizedCapTransportStatement` is an auxiliary result for extending
the fibre calculation of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §§7.4–7.5 (pp. 117–118 and 122–124), to the points used in
§7.7 (pp. 129–130). It uses the radical of the polarization of §7.1.4
(pp. 111–112). The statement describes the functoriality needed when
one has a closed point calculation on a stratum.

Let X have Noetherian underlying space. Take bounded constructible
complexes H and A with a derived cap map H ⊗ A → A and an alternating
coefficient pairing on ordinary degree −1 of H. A map of the chosen
pro-étale points from s to t gives the direction from t to s on fibres.
Assume a natural linear transformation of these fibre functors which
transports germs along that map. Require surjectivity on ordinary degree
−1 of H and bijectivity on every ordinary cohomology sheaf of A.

Under these assumptions `HasPolarizedCapModelAt` at t implies the same
condition at s. Surjectivity suffices for H because transporting the
pairing identifies the radical at t with the inverse image of the
radical at s. The total stalk of A changes by a linear equivalence,
which intertwines the cap operators on corresponding vectors. The
existence of points and maps with these transport properties is a
separate geometric question.
