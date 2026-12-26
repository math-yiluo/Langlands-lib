# Proof of the first two prime factors at a quasi-split choice

`Langlands.Endoscopy.Cover.choicePinning` proves `ChoicePinningStatement`
of the module `Langlands.Endoscopy.Cover.ChoicePinning` (see its
[page](ChoicePinning.md)). The statement concerns Kaletha, *Covers of
reductive groups and functoriality*,
[arXiv:2209.14357v2](https://arxiv.org/abs/2209.14357v2), §4.1, Lemma 4.1.6,
(4.3.2)–(4.3.3) and the first two terms in the proof of Proposition 4.5.1.
The Lean proof assembles the named premises of the statement; it has three
private auxiliary results.

## Surjectivity of the projection

`project_surjective` shows that the projection of `CoverDatum.DoubleCover`
onto the rational points of the torus is surjective whenever a family of
units $a_\alpha$ is Galois equivariant and satisfies $a_{-\alpha}=-a_\alpha$.
It solves the lifting equation one signed orbit at a time. Write $t$ for
the value of the root on the given rational point.

* At an asymmetric root the coordinate is $t$ itself.
* At a symmetric root let $\sigma$ be an automorphism taking the root to
  its negative, so that $\sigma(t)=t^{-1}$. If $t\ne-1$, put $z=1+t$;
  then $t\,\sigma(z)=t+1=z$. If $t=-1$, put $z=a_\alpha$; then
  $t\,\sigma(z)=-a_{-\alpha}=a_\alpha$.

In each case $z$ is fixed by the stabilizer of the root: $t$ is, and so is
$a_\alpha$ by Galois equivariance. These coordinates together give an
element of the lift group whose image in the cover projects to the given
point. Unlike the general section in `Langlands.Endoscopy.Cover.LiftSection`,
this needs no Galois correspondence, because the units $a_\alpha$ already
supply the anti-invariant elements.

## The extension by the sign group

`rootExtension` builds a `GroupExtension` by $\mu_2$ whose inclusion and
projection are exactly `CoverDatum.inl` and `CoverDatum.projection`.
`VerticalCharacterStatement`, applied to a χ-datum, gives the injectivity of
the inclusion and the description of each fibre of the projection. The
fibre over the identity shows that the range of the inclusion is the kernel
of the projection, and surjectivity comes from `project_surjective`.

`forgetTorusIso` turns an isomorphism of commutative group schemes into an
isomorphism of their underlying group objects.

## The main proof

In `choicePinning`, the admissibility of the quasi-split choice
(`IsAdmissibleEmbedding`) supplies isomorphisms over the separable closure
between the split tori of the pinnings `dG`, `dH` and the base changes of
the two tori of the choice. Through `forgetTorusIso` and
`IsSplitTorus.of_iso` their inverses show that both tori split over the
separable closure. The premise `ConjugatingIsoMaximalTorusStatement` gives
maximality of the torus in $H$. The isomorphism `c.embedding`, an
isomorphism by hypothesis, then meets the hypotheses of
`DifferenceCoverStatement` and `RootPinningStatement`.

`RootPinningStatement` gives the Galois root set for the roots of $G$
outside $H$. For the cover datum `CoverDatum.ofRootSet` of these roots,
`DifferenceCoverStatement` and the χ-data of the choice give the χ-datum
condition. The $a$-data of the choice, restricted to the same roots, feed
`project_surjective`, and `rootExtension` gives the extension $E$.

`RootPinningStatement` with the χ-data then gives the unique algebraic
χ-character $\theta$. With the $a$-data, the splitting value `deltaI` of the
inverse datum and the hypothesis that the roots outside $H$ do not take the
value $1$ at the image point, it gives the unique pinning function $P$. For
any such $P$:

* membership in `genuineSpace` is the kernel law of the pinning function,
  after rewriting the inclusion of $E$ as `CoverDatum.inl`;
* for every admissible replacement $b$ of the $a$-data, the criterion of
  `RootPinningStatement` reduces the prescription for $b$ to the change law
  of `deltaI`, which the premise `TransferFactor.Weil.DeltaIADataChangeStatement`
  supplies;
* the product formula at every lift of the image point is the comparison of
  `RootPinningStatement`, after rewriting the projection of $E$ as
  `CoverDatum.projection`; its right side `deltaI` times `deltaIIOf` is by
  definition `choiceDeltaI` times `choiceDeltaII`.

The proof raises the heartbeat limit to 1,200,000 for this theorem.
