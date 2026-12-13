# Raising after a perturbed lowering operator

Let $H,e,f$ be complex endomorphisms satisfying $[e,f]=H$, $[H,e]=2e$ and $[H,f]=-2f$. Suppose every vector belongs to a finite-dimensional $H$-stable space and every eigenvalue of $H$ has negative real part. For any $C$ commuting with $H$, `injective_raisingAfterLowering_add` proves that $e(f+C)$ is injective. This strengthens the linear injectivity needed in the negative-spectrum argument when an equation is known only after multiplication by the raising operator.

First $ef$ commutes with $H$. If its kernel contains a nonzero vector, intersect it with a finite-dimensional $H$-stable space containing that vector. The intersection contains an eigenvector $v$ of weight $c$. The vectors $w_j=e^jv$ have weights $c+2j$ whenever nonzero, so there is a last nonzero $w_n$. Using $efv=0$ and commuting $f$ through successive powers of $e$ gives
$$
f w_{j+1}=-(j+1)(c+j) w_j.
$$
Thus $c=-n$ and $w_n$ has weight $n$, contradicting negativity.

For the perturbation, `eq_zero_of_commuting_eq_raising` adapts the finite-dimensional trace argument of `LoweringOperatorPerturbation`. Suppose $Y$ is injective and commutes with $H$, $Z(H+a)=HZ$ for $a\ne0$, and $Yv=Zv$. On the finite cyclic space $W$ of $v$, the identity $YH^jv=Z(H+a)^jv$ gives $YW\subseteq ZW$. Dimension forces equality. The automorphism $Y^{-1}Z$ of $W$ then conjugates $H$ and $H+a$, so equality of traces forces $W=0$. Apply this with $Y=ef$, $Z=-eC$ and $a=2$.

`injective_subquotient_raisingAfterLowering_add` descends these relations to a subquotient and obtains the spectral hypotheses from monic annihilators of a scalar translate of the Cartan operator. This form allows the relations to be used on distributions modulo vanishing in an open neighborhood.
