# Inertia on transferred geometric cameral lifts

`Langlands.Ngo.OrdinaryInertiaStatement` supplies the inertia hypothesis of
`HasEndoscopicInertia` for the ambient regular centralizer of an ordinary
matching pair. The distinction between the Weyl group of the endoscopic
root system and the whole stabilizer of $\kappa$ matters here. Ngô uses the
former in the description of the dual of the local component group following
Corollary 3.9.6 in *Le lemme fondamental pour les algèbres de Lie*, pp. 52–53.
This is a derived assertion about the matching data of §1.9.

Write $K=F^{\mathrm{sep}}$ and let $U$ be the inertia fixed field in $K$.
`unramifiedGenericPoint` is the map from $\operatorname{Spec} K$ through
$\operatorname{Spec} U$ to $\operatorname{Spec}\mathcal O_U$, over
$\operatorname{Spec}\mathcal O_F$. Restriction along this map is surjective
on sections of the common reducing torsor. This assertion concerns the
reducing frame alone. The cameral lift can require ramification.

An endoscopic cameral frame `GeometricLift` exists over $K$. For every such
frame, `geometricTransfer` uses the same reduction to give an ambient frame.
There exists a `GeometricChart` identifying the cocharacter lattice of the
ambient centralizer with the abstract lattice at that frame. In **every**
such chart, each inertia element acts on cocharacters by the coweight
equivalence of an element of the embedded endoscopic Weyl group. The
statement specifies the image of the action and makes no choice of a
homomorphism lifting it. Identifying the transported dual parameter with
$\kappa$ in these coordinates is a separate assertion.
