# A square-integrability criterion using double cosets

`kpContractingTraceDecay` proves `KPContractingTraceDecayStatement`, a criterion inspired by the positive trace argument of Flicker and Kazhdan, *Metaplectic correspondence*, §21. Consider an indexed family of genuine admissible smooth representations of the cover. Fix an index $i$ with unitary central character. For each maximal standard parabolic let $t$ be the first block uniformizer power and let $q$ be its inverse half-modulus.

Suppose that at every sufficiently small compact open level $K$ with the stated Iwahori decompositions and contraction properties there is a finite subset containing $i$, with positive real weights, for which the weighted sum of traces on the mass-normalized double cosets $Kt^{dk}K$, multiplied by $q^{dk}$, tends to zero as $k$ tends to infinity. The subset, the weights and the positive integer $d$ may depend on the parabolic and level. Then the representation at $i$ is square-integrable modulo center.

`kpStrict_of_contracting_trace` applies `distribution_kpContractingTest_jacquet` to rewrite the normalized traces for positive $k$ as power traces of finite-dimensional operators on Jacquet fixed spaces. By `kpPositiveTraceDecay` every eigenvalue of the $d$-th power has modulus less than one. This gives the same strict bound on the original eigenvalue.

For a normalized Jacquet eigenvector, transport it to radical coinvariants and take an open stabilizer for the ordinary Levi action. Choose a sufficiently small ambient Iwahori level whose intersection with the Levi fixes the vector. The strict bound then applies to the chosen eigenvalue. Admissibility gives local strict spectrum from this eigenvalue test, and `kpCasselmanSufficiency` gives the conclusion.
