# Factor models at ordinary concave depths

The factor sets `concaveFactorSet` are the minimal congruent torus image at
\(g(0)\) and the root blocks \(U_{a,x,g(a)}U_{2a,x,g(2a)}\). An absent doubled
root contributes the trivial subgroup. The torus depth is nonnegative. Every
individual root filtration occurs in its block, and both constituents of a
block lie in `depthMoyPrasad`. This gives the generation formula
`depthMoyPrasad_eq_iSup_of_factorSets` for subgroups with these underlying
sets. The inclusion and equality lemmas compare depths only on
\(\Phi\cup\{0\}\).

`exists_concaveRootBlockModel` treats a root with a double using
`twoDepthBlockModel`. It retargets the unitary model along the isomorphism
between the two representatives of the root subgroup. Its congruence formula
uses \(g(2a)\le 2g(a)\), the concavity inequality at \(a+a\). If the doubled
root is absent, the singleton-root model with its congruence formula
represents the entire block. `TorusRootModelFamilyData.exists_concaveFactorModel`
uses the minimal congruent torus model at the index `none`. The resulting
models are smooth with geometrically connected fibres, and their congruence
subgroups of order \(n>0\) map onto the factor sets at \(g+n\).

The factor sets are from Kaletha and Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Definition 7.3.3 and §8.5.1, printed pp. 247 and 310
(PDF pp. 278 and 341). The comparison of root models and their congruence
subgroups is the integral-point form of Proposition C.5.1, printed
pp. 703–704 (PDF pp. 734–735). The torus step uses the minimal congruent
model and its shift formula as in Definition B.10.8 and Propositions
B.10.9–B.10.10.
