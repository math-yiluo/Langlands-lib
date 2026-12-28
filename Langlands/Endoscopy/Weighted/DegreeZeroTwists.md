# Frobenius twists and the degree-zero component group

This calculation relates the [Frobenius classes](FrobeniusTwistAverage.md) of a commutative group scheme over a finite field to the [component factor](PairedTraceCenters.md) of a paired trace. Its motivation is the use of cocharacter coinvariants and the degree-zero part in C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*, §§15.1–15.2 and (17.2.3).

## Integral degree

Write $m$ for a monodromy action on a root datum with cocharacter lattice $Y$, and $p:Y\to V=Y_m$ for passage to coinvariants. The kernel of $p$ is `centerRelations D m ∅`. The two presentations use opposite signs for their generators, so they give the same integral subgroup. Let $d$ be the [degree map](ToralMonodromyDegree.md) on $V$ obtained by pairing with every invariant weight.

Suppose this relation subgroup agrees with the equations of an elliptic relation lattice $E$. Then `ToralMonodromy.card_degree_kernel` gives
$$
|\ker d|=E.\mathrm{order}.
$$
Indeed [the dual fixed group calculation](ToralNeutralDegree.md) identifies the left side with the index of the neutral subgroup in the fixed dual torus. The fixed group annihilates the relations and its neutral group annihilates their saturation. The saturation equality and component index formula for $E$ give the result.

## Geometric inputs

Let $G$ be a commutative group scheme locally of finite type over a finite field $k$, with geometric Frobenius $\sigma$ on $G(\bar k)$. A `TwistAverage.DegreePresentation` supplies a homomorphism $c:G(\bar k)\to V$ with kernel the geometric points of the identity component and image $\ker d$. It also supplies the following compatibility for a specified datum automorphism $\tau$. Whenever $c(x)=p(y)$, one has $c(\sigma x)=p(\tau y)$, where $\tau$ acts covariantly on cocharacters.

This is conditional on the component calculation for $G$. In a Picard application it requires an identification of the components in degree zero, including their Frobenius action.

## Twists

Assume $y-\tau y\in\ker p$ for every $y$. This holds when $\tau$ belongs to the monodromy image. In view of surjectivity of $p$, the compatibility gives $c(\sigma x)=c(x)$ for all $x$. Consequently $x\mapsto x(\sigma x)^{-1}$ takes values in $\ker c$. Lang surjectivity on the neutral component gives the reverse inclusion. Restricting $c$ to the indicated codomain and applying the quotient isomorphism theorem yields `DegreePresentation.index`, an isomorphism
$$
G(\bar k)/(1-\sigma)G(\bar k)\simeq \ker d
$$
which takes the class of $x$ to $c(x)$. Thus the order of the twist group is $E.\mathrm{order}$ under the relation hypothesis above. When $G$ is quasi-compact and the point module is smooth, `card_pointH1` gives the same order for continuous first cohomology by the Frobenius evaluation isomorphism.
