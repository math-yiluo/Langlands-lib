# Second adjunction from an open rational subgroup

`OpenDynamic.secondAdjunction` gives the existence of an adjunction with
normalized induction for $P=MU$ on the left and the normalized Jacquet
functor for $Q=MO$ on the right. This is a derived construction for the
opposite Jacquet argument in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, §6.4, proof of Lemma 6.4.3(1). It adapts the construction
in `LeviSecondAdjointnessStructure` to a group $\Gamma$ with an open
embedding of rational points as in `OpenDynamic`.

The field is nonarchimedean local. The rational points and $\Gamma$ are
locally compact nonarchimedean groups, with the Hausdorff hypotheses in the
theorem. Both radicals lie in the image, and the cocharacter centralizes
all of $M$. Assume the two semidirect decompositions, closedness of $P,U,O$,
continuity of the projection from $P$, and compactness of the left quotient
by $P$. The Haar hypotheses are unimodularity of $\Gamma$, equality of the
modular character of $P$ with the scaling character on $U$, and reciprocity
of the scaling characters of $O$ and $U$ on $M$.

* `radicalRestriction` restricts an embedding to a topological group
  isomorphism from the preimage of a subgroup contained in its range onto
  that subgroup. `compactLimit` transports compact subgroup containment
  for a dynamic unipotent group through this isomorphism. Applying this
  also to the inverse cocharacter gives the property for both radicals.
* `eq_one_of_mem` proves $P\cap O=\{1\}$. For $x=mu$ in the intersection,
  lift $x$ and $u$ through the embedding. The product of the first lift and
  the inverse of the second lies over $m$, hence in the dynamic Levi.
  Uniqueness of opposite factorization forces the first lift to be trivial.
* Compact subgroup containment gives unimodularity on $U$ and exactness
  of the Jacquet functor for $O$. Take stable-lift duality for the inverted
  chart and natural integral duality for the compact quotient. These give
  the adjunction by `nonempty_secondAdjunction_of_stableLift`.
