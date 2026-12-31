# Rigidity of an automorphism fixing one regular frame

Let $k$ be finite and $F=X\times_B S$ admit a universally closed map to
$\operatorname{Spec} K$ for an algebraic extension $K/k$. Take a Higgs
parameter $a$ on $F$ with invariant map $\chi:V\to C$ over $X$. Suppose
$G$ over $X$ is smooth and affine with geometrically connected fibres,
and the commutative centralizer $J$ over $C$ is smooth and affine. Write
$H=J_a$. Suppose stabilizer evaluation identifies the centralizer with
the stabilizer on an open $U\subseteq V$. Let $R\to F$ be a quasi-compact,
schematically dominant map from a connected scheme such that $a|_R$ lands
in an open of $C$ whose inverse image under $\chi$ lies in $U$.

`HasToricCurvePoint k H R` means that there is an algebraically closed
extension $L/k$ of transcendence degree at most one and a quasi-compact,
schematically dominant map $d:\operatorname{Spec} L\to R$ such that the
pullback of $H$ along the composite to $F$ is a torus. Assume this
condition. Let $W\to R$ over $F$ be a marking with $W$ nonempty.

Then `eq_id_of_fixed_frame` says that an automorphism of a Higgs pair of
parameter $a$ fixing a frame on $W$ is the identity. Consequently
`fieldFrames_thin` gives at most one arrow between any two objects with
frames of a prescribed lifted field on $W$. Indeed every endomorphism in
this groupoid fixes the given frame. Composing one arrow with the inverse
of the other proves uniqueness. This is the thinness criterion for the
marked presentation of the Higgs fibre.

## Proof of rigidity

Write $Q$ for the bundle of the pair and $T=Q\times_F R$. The torsor
$Q\to F$ has geometrically connected fibres by `FrameWeil.torsor_geometric`
and is universally open by flatness and local finite presentation. Thus
$T$ is connected. Every frame above $R$ has field in $U$ by compatibility
of the field with the parameter. Take the frame $r$ over $T$ given by the
projection to $Q$ and its centralizer displacement $y$ under the
automorphism.

Lift $d$ to $T$, using surjectivity, local finite type and algebraic
closedness. In every frame over $d$ the evaluation of the value of $y$ on
this lift equals the value of the global bundle gauge. Hence
`exists_gauge_exponent` gives a natural number $m$ invertible in $k$
annihilating that value. The map $y^m$ is invariant under changing the
frame. Flatness of $T\to R$ and schematic dominance of $d$ therefore
give $y^m=1$ by `eq_one_of_invariant`.

The marked frame determines a map $W\to T$ where $y=1$ by uniqueness of
displacement. The exponent is invertible on $F$ via the structure map to
$\operatorname{Spec} K$. The connected marked torsion criterion now gives
$y=1$ on $T$. Thus the automorphism fixes the projection frame $r$.
Finally $T\to Q$ is schematically dominant by flat base change, and $Q$
is separated over $F$ by affineness of the torsor. Equality extends to the
entire bundle.
