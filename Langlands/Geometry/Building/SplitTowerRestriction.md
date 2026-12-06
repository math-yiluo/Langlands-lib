# Field restriction and coefficient conjugation in a tower

`RootFunctionFamily.towerFieldRestrict` evaluates a family for the direct upper base change on characters and rational points extended from the intermediate field. The torus and group comparison isomorphisms identify this with ordinary field restriction from the iterated base change.

`RootFunctionFamily.towerFieldRestrict_galoisAction` uses the Galois transport of the character tower map and of the rational section extension. Both test arguments transform under the restricted coefficient automorphism, so the two induced actions on the restricted family agree.
