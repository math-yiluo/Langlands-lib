# Conjugation on the connected dual centralizer

`Langlands.Ngo.dualConjugationComparison` proves
[`DualConjugationStatement`](Conjugation.md). Write $i$ for the given embedding
of the endoscopic dual $\widehat H$ into $\widehat G$, $A$ for conjugation by
the extended normalizer element $n$, and $g$ for the pinned lift of $o_H(p)$.
If $q(n)=\theta(p)$, there is a point $t$ of the common dual torus such that
$$
A\circ i = i\circ \operatorname{Int}(t)\circ g.
$$
This is an equality of complex group scheme maps. The argument uses the
supplied neutral embedding and normalizer quotient for the selected base.
Membership of $p$ in `KappaPi0` already gives stabilization of $\kappa$ and
preservation of that base, so the comparison needs no further use of
`IsKappaBase`.

## Restriction of conjugation

`conjugateSection` multiplies the quotient's conjugation formula on the right
by $n$ and takes the first coordinate of the semidirect product. The result,
using `dualConjugation_hom`, identifies the action of $A$ on each torus
section with the action of $q(n)$. In particular $A$ fixes the section of
$\kappa$.

`restrictToNeutral` uses the presentation of $i$ through the identity component
of the smooth affine group $C$ representing the point centralizer. On each
test scheme the image of $i$ commutes with the pullback of $\kappa$. Applying
$A$ preserves that relation, so `SubgroupFunctor.IsRepresentedBy.factorHom`
factors $A\circ i$ through $C$. Connectedness of $\widehat H$ then gives a
factorization through $C^\circ$ by `IdentityComponent.factor`. Transport back
to $\widehat H$ gives $f$ with $i\circ f=A\circ i$. The same argument for
$A^{-1}$ gives an inverse by cancellation of the monomorphism $i$.

## Identification on the torus and the inner correction

The inclusion square for $i$ identifies the torus sections on both sides.
`kappaOH_coweight` identifies the contravariant coweight map for $o_H(p)$
with that for $\theta(p)$, including the Weyl coordinate. Precomposition
therefore gives the same action on dual torus points. Cancelling $i$ in the
section formula shows that $f$ has this action.

By `dualPointAction_section`, $g$ also has this action. `comparePinned` writes
each torus point as the image of one under $g$, so $f\circ g^{-1}$ fixes all
torus points. The torus is smooth over $\mathbb C$, hence reduced and locally
of finite type, and $\widehat H$ is separated. Thus `hom_ext_rationalPoints`
gives equality on the torus as a scheme.

`torusCorrection` applies `SplitPinning.exists_eq_rootScalingIso` to express
this automorphism as a tuple of simple-root scalings. The projection from the
pinned torus to the simple-root torus is surjective by
`rootScalingProjection_fppf`. Both tori are smooth and the field is
algebraically closed, so `rationalPoints.map_surjective_of_surjective` lifts
the tuple to $t$. Evaluating `rootScalingAction_restrict` on every test
scheme identifies the scaling automorphism with conjugation by $t$.
Composing on the right by $g$ and then applying $i$ gives the displayed
formula.
