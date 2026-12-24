# Moving the regular element of a parabolic pair

Waldspurger, *La formule des traces locale tordue*, §2.8, pp. 40–41, uses the pair
with parabolic $\operatorname{ad}_\gamma(P)$ in the construction of the
operator on an induced representation. This operator enters the elliptic
parameters of Mœglin–Waldspurger IV.1.2, p. 429.

`Induction.imagePair` realizes this change for any action
$A\in\mathrm{splitActions}(P,\theta)$ on the split Lie algebra. It keeps
$\mathfrak a_P$ and replaces the regular element $H_0$ by $AH_0$.
A Lie automorphism inducing $A$ makes $A$ injective, hence surjective by
finite dimensionality. If $Y$ centralizes $AH_0$, its inverse image
centralizes $H_0$ and therefore all of $\mathfrak a_P$. Applying the
Lie automorphism back proves the regularity required for a parabolic pair.
The condition on the central action in `splitActions` is compatible with
this construction and is unused in the regularity argument.

`Induction.ImageParabolicStatement` concerns a topological group
automorphism $a$ satisfying $a(\exp Y)=\exp(AY)$ on the split part.
It states that the two full Levi subgroups are equal and that $a$ sends
the Levi, nilradical and inducing subgroup onto their counterparts for
the image pair. The statement is derived from the centralizer and
contraction descriptions of these groups. In particular, $a$ need not
preserve the chosen maximal compact subgroup.
