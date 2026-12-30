# Transporting a packet assignment

`Langlands.Endoscopy.Cover.LeviPacketsStatement` states the formal
implication in Kaletha, *On L-embeddings and double covers of tori over
local fields*, Amer. J. Math. **148** (2026), Fact 6.4.4 and Remark 6.4.5,
p. 1284. The ordinary packet assignment and its compatibility with twists
by co-central characters are hypotheses.

The two `Refined.Parameters` structures `P` and `Q` describe classes of
parameters from $W\times J$ to the ordinary and covered Levi L-groups,
respectively. Here $J$ denotes the auxiliary factor of the parameter group.
A nonempty family of Weil-form isomorphisms $\tau_k$ fixes the dual Levi
and the projection to $W$. `RespectsParameterTests` requires that the
algebraicity and Jordan decomposition tests hold after transport of the
chosen representatives in both directions. Projection and continuity on
$W$ follow directly from the isomorphisms. For each $k$ the statement gives
a unique equivalence $e_k$ of parameter classes carrying each representative
to the class of its composite with $\tau_k$, up to dual Levi conjugacy.

On the group side use spectra `R` on the ordinary group $M$ and `B` on its
cover $X$. For each index $k$ let $\chi_k$ be genuine and $h_k$ the
equivalence from ordinary to genuine classes given by pullback along $\pi$
and tensoring with $\chi_k$, in the sense of `IsClassTwist`. These are
inputs as in `LeviRepTwistStatement`. In the application the indices record
χ-data and auxiliary choices, and the characters are pulled back from the
abelianization cover.

The relation `matched` specifies which central cochains $c$ and ordinary
characters $\delta$ are to be compared. The map $\kappa$ includes the centre
of the dual Levi into the ordinary L-group. For each ordered pair $k,l$
one requires a matched pair with

$$\tau_k(y)=\tau_l(\kappa(c(w))y),\qquad
  \chi_k(x)=\chi_l(x)\delta(\pi(x)),$$

where $y$ lies over $w$. This compares the maps on the groups themselves.
In the motivating case $c$ comes from the ratio of the two abelianization
cochains mapped to the dual centre, and $\delta$ is the corresponding
co-central character. The statement does not construct this matching.

The assumed bijection of ordinary parameters with their packets is written
as an injective assignment of nonempty sets of classes. Compatibility says
that the packet of a parameter twisted by a matched $c$ consists precisely
of the $\delta$-twists of the original packet. Then there is a unique
injective assignment of nonempty genuine packets satisfying, for every $k$,

$$\Pi^+_{e_k(\phi)}=h_k[\Pi_\phi].$$

Indeed, for $e_k(\phi)=e_l(\phi')$ the change to $\phi'$ uses $c$, up to
conjugacy, while tensoring with $\chi_l$ after a $\delta$-twist gives the
same class as tensoring with $\chi_k$. Comparing in both orders gives
equality of the images. This is independence of the auxiliary choice at the
packet level. It asserts no existence of the ordinary correspondence and
uses no internal labelling of packets.
