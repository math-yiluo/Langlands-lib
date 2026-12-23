# Compact restrictions and the central correction

The change of Weyl representatives in the nonarchimedean reduction of AGIKMS v3, §§2.1–2.3, can affect the inducing space. These auxiliary lemmas track this effect while comparing sections at two twists.

Let the three representatives satisfy $w=ba z$ with $z$ central in the original Levi. `LiftProduct.returnTarget` takes the target of a common-Levi operator back to the final induced model. At $g$ it evaluates at $b^{-1}g$, applies the inverse inducing-space identification and the scalar Haar scale, then applies the normalized action of $z^{-1}$. `returnStandard_apply` factors the full `returnStandard` through `standardSource`, the given common-Levi operator, and this target map.

Suppose that $a,b,w$ belong to a subgroup $K$. Then $z$ lies in $K$ and $az^{-1}a^{-1}$ belongs to the intermediate Levi in $K$. If the two intermediate actions agree there and the linear identification is fixed, intertwining and injectivity show that the source actions agree at $z^{-1}$. The same half-modulus scalar occurs on each side, so `correction_eq` gives equality of the full corrections.

For twists by two characters with open kernels, `standardSource_eq_on` transports agreement of sections on $K$ by evaluating at $a^{-1}k$. `returnTarget_eq_on` transports agreement in the other direction by evaluating at $b^{-1}k$ and using `correction_eq`. It assumes that the characters agree on the intersection of the intermediate Levi with $K$. The intended application takes $K$ compact and the twists unramified.
