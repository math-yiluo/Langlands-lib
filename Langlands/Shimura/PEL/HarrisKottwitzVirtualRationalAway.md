# The rational form and the away differences

`VirtualReference.RationalAwayFrame` records a bimodule frame for the
prime-to-$p$ Tate module and a trivialization of the Tate twist in which
changing the reference pairing by a single rational fixed unit $b_0$
gives the Hodge pairing $H$. This is a hypothesis on the comparison
before conjugating the rational similitude to the specified away class.

`RationalAwayFrame.exists_away_gram` constructs finitely supported away
changes $b_l$ giving the required matching. At every such place the
quotient $b_l/b_0$ is an involution norm in the ambient algebra.

Indeed, let $w$ be the adelic conjugator. The comparison of $H$ with its
transport supplies a conjugation-fixed unit $d$ of the extended commutant
satisfying $H(xw,ywd)=H(x,y)$. Substituting $xw^{-1}$ and $w^{-1}$,
using right adjunction and nondegeneracy, gives $d=w^{-1}(w^{-1})^*$.
Thus $d=u^*u$ for $u=(w^{-1})^*$. For the reference pairing the comparison
unit is $db_0$. The away representative construction gives an adelic
commutant unit $z$ with $db_0=b_l z^*z$ at $l$ and yields the matching.
Cancelling in the commutative tensor algebra and taking the inclusion
into the ambient algebra identifies $b_l/b_0$ with the component of
$(uz^{-1})^*(uz^{-1})$. Evaluation commutes with the involution.

`RationalAwayFrame.exists_differences` joins these changes to any supplied
matching change at $p$ whose norm sign is the product of those of $b_0$
at $p$ and infinity. The quotient comparison and quadratic reciprocity
give `FiniteParity`, with the same Dieudonné realization used in the
matching at $p$.
