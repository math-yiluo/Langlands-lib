# Rational Weyl group and representatives for pullback

MW IV.1.1, p. 425 uses the normalizer of a minimal twisted Levi modulo its ordinary Levi. The action of IV.1.4, p. 433 involves pullback. This module isolates the group and the compatibility needed for pullback. The elementary coset argument works for any `MW.LeviSpace` over a field.

For a twisted Levi $A$, `RationalLeviWeyl A` consists of the sets $gA(F)$ in `A.weyl A`, where $A(F)$ here denotes the **ordinary** Levi subgroup `A.points`. The rational element $g$ carries the embedded twisted space to itself by twisted conjugation on all test schemes. The group law is set multiplication, with identity the ordinary Levi subgroup and inverse given by inverting the elements of the coset. Finiteness comes from `MW.LeviSpace.weyl_finite`.

`IsSection r` selects a transporter $r(s)$ from the coset of $s^{-1}$. `RationalLeviWeylStatement` asserts existence and the following rules.

* The representative of the identity belongs to $A(F)$, and $r(st)(r(t)r(s))^{-1}$ belongs to $A(F)$.
* Suppose $A(F)\subseteq B(F)$ for a second twisted Levi $B$. Then $r(1)$ transports $B$ to itself with trivial coset. Changing the section leaves the coset $r(s)B(F)$ unchanged and preserves the condition that $r(s)$ transports $B$ to a specified twisted Levi $D$.
* If $r(s)$ transports $B$ to $D$ and $r(t)$ transports $D$ to $E$, then $r(st)$ transports $B$ to $E$ and its coset is the product $r(t)D(F)\,r(s)B(F)$.

These rules follow by passing from equality of cosets for $A$ to equality for $B$ and using the transporter multiplication law of `MW.LeviSpace.Transports.coset_mul`. The assertions about larger Levis require only inclusion of ordinary rational point subgroups.
