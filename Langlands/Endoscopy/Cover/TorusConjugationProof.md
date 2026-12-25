# Lifting conjugation through the central product

`torusConjugation` proves `TorusConjugationStatement`. This supplies the
conjugation action for the presentation in Kaletha, *Covers of reductive
groups and functoriality*, §2.3, Lemma 2.3.2, p. 21. Write $p:C\to G$ for
the map from the simply connected cover of the derived group, $T$ for the
chosen maximal torus and $U=C\times_G T$ for its preimage.

In `TorusConjugation.exists_action` choose a central torus $R$ such that multiplication with the derived
subgroup is surjective. Then $q:R\times C\to G$ given by
$q(r,y)=r p(y)$ is surjective, by base change of the covering followed by
that multiplication. It is flat by the flatness result for surjective
commuting multiplication and quasi-compact by affineness. Its kernel is
central by `CommutatorCoverImage.isCentral_kernel_coverMultiplication`.

`TorusConjugation.descend` acts on $C$ by conjugation through the second
factor of $R\times C$. Elements of the kernel commute with every $(1,c)$,
so this action descends along $q$. In `TorusConjugation.restrict` we
restrict the descended action to $T$. For a local lift $(r,y)$ of a torus
point $t$, conjugation by $y$ projects to conjugation by $t$ since $r$ is
central. Moreover $r$ lies in $T$ because a maximal torus is its own
centralizer. Thus $p(y)=r^{-1}t$ lies in $T$ and $y$ comes from $U$ by
the pullback property. Commutativity of $U$ shows that the action fixes
its points. Both identities descend from the local lift. For $u$ in $U$
we can directly use the lift $(1,u)$ to recover conjugation by $u$.

Finally `TorusConjugation.continuous_pair` forms a point of a product of
affine groups by multiplying the images of the two continuous coordinate
inclusions. Postcomposition with the algebraic action gives joint
continuity by `TorusConjugation.continuous_action`. Evaluating the three
identities over the base field finishes the proof.
