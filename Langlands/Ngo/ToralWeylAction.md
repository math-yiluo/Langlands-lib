# Left Weyl action on the split toral cover

This module implements the action and graph maps for the split quotient of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.1, printed pp. 8–9.
The constructions work over a commutative ring `k`. For a root datum `P` with
character lattice $X$, put $B=\operatorname{Sym}_k(k\otimes_{\mathbb Z} X)$
and $A=B^W$. In `Langlands.Ngo`, `toralInvariantAction` regards each
`toralAction` map as an $A$-algebra endomorphism of $B$, using the defining
property of the invariant subalgebra. The monoid laws follow from those of
`toralAction`. The lemma `toralInvariantAction_fixed` recovers an invariant
from each fixed polynomial. For finitely many roots,
`rootDiscriminant_mem_of_root_mem` places the pullback of the discriminant in
any ideal containing a root form, by divisibility of the product by that factor.
These ring constructions allow independent universes for $k$ and $X$.

`toralTranslate k P w` is the spectrum map of the action of $w^{-1}$ on
functions. Contravariance of spectrum gives the left action law
$T_{wv}=T_w\circ T_v$. Each map is over `toralCover k P` since the inclusion
of $A$ is fixed under the action.

For a finite root set, `toralRegularSource` is the preimage of `toralRegular`
and `toralRegularCover` is the restriction of the quotient to that open.
Compatibility with the quotient lets `toralRegularTranslate` restrict the
action to this source. The restricted identity, multiplication and projection
laws follow by cancelling the open immersions. Finally `toralRegularGraph`
is the map into the self-pullback of the restricted cover with components
$(T_w,\mathrm{id})$, in that order. These definitions and laws do not require
a characteristic bound.
