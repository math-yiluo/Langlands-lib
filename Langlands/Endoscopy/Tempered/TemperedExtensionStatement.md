# The paired extension on a tempered inducing class

`TemperedExtensionStatement` gives an operator comparison for the
self-dual block presentations of `PacketTable`. Its source is AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §1.10, pp. 29–31, Lemma 6.3.1,
pp. 106–107, and Appendix D.2, pp. 181–182. It extends the method of
separating the factors of the defining identity in the maximal
parabolic calculation to signed permutations by using ordered cycles.

Fix a proper presentation of a tempered key and a common field model.
Assume the ordered orbital, image and lifting statements. The ordered
realization supplies the generator conjugations, the Levi factors,
compatible cuts, charts and the full matching normalization for the
extension in question. Use compatible irreducible standard sources and
tempered matrix coordinates for the GL factors. Assume presentations at
the ambient and residual keys, the trivial endpoint, and ECR1 for smaller
tempered keys. At smaller tempered keys with the residual group index
assume pairing, ECR2 and multiplicity freeness, together with the
pairing bijection and even action in the positive even orthogonal case.

There exists a twist family inducing the specified automorphisms and
preserving every GL Whittaker functional on the blocks that occur.
Every such family descends from the given sources, gives the signed
conjugations and has involutive block automorphisms on these blocks.
For every Weyl word and residual component representative one obtains
matching with the prescribed shift and the Levi product trace identity.
At split $O(0)$ the shift is the identity.

For a class $c$ represented by a residual occurrence $k$, a Weyl element
$w$ and a full residual component $a$, the conclusion `ScalarAt` is
an equality of linear maps

$$
 A(w,a,c) = \langle a,k\rangle\,(U_{\rm signed}(w)\otimes 1).
$$

`ResidualFormula` includes the action of a residual left multiplier on
the second tensor factor. `ChangeCancels` expresses cancellation with
the inverse translate when a representative is changed by a Levi
element. `ExtensionMultiplicative` gives composition on the inducing
space with product $ww'$ and sum $a+a'$. These assertions concern the
extension before the normalized integral. The result does not construct
the geometric realization, treat arbitrary non-self-dual inducing data,
or assert multiplicativity of the integrals.
