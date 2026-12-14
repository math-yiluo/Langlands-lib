# The Hodge pairing in the rational frame

This module compares the prescribed away pairing with an abstract pairing
in the rational Frobenius frame, for the regular case of Kottwitz,
*Points on some Shimura varieties over finite fields* (1992), §18,
Lemma 18.1, pp. 439–440.

Write $w$ for `awayConjugator`, $g$ for the rational entry, and $a$ for
the away entry, so $wg=aw$. The matching condition gives equality of the
multipliers of $g$ and $a$ after applying each projection and extending to
an algebraic closure. Injectivity of each field extension and equality of
restricted products componentwise prove `matching_multiplier`.
Consequently the relation $g w^{-1}=w^{-1}a$ holds also with $g,a$
replaced by their adjoints. This follows by multiplying on the left by
$g$ and using the common central multiplier.

`awayHodge` pulls the prescribed form back by right multiplication by
$w^{-1}$. Perfection follows by scalar extension and transport. The form
is alternating and retains the prescribed left adjoint. The preceding
intertwining identity gives the correct right adjoint on $g$.

In the division case, let $B$ be a perfect alternating form in the
rational frame with the prescribed left adjoints and with the involution
as right adjoint on $K[g]$. Applying `VirtualForms.exists_fixed_unit`
and cancelling $w^{-1}$ gives `exists_awayHodge_change`. For a conjugation-fixed
unit $d$ of the away scalar extension of $K[g]$, the value $B(xw,ywd)$
is the original Hodge pairing of $x,y$. The existence of such a reference
pairing $B$ is a hypothesis of this comparison.
