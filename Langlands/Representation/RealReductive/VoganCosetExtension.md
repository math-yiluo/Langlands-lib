# An intertwiner supported on a double coset

`CompactExtension.cosetLift` supplies the group construction for extending a compact Levi intertwiner to a coinduced representation. It applies to a homomorphism $j:L\to J$, a subgroup $H$ of $J$, representations $\rho$ of $L$ and $\theta$ of $H$, and a linear map $f$ between their spaces. The hypothesis is that $f\rho(a)=\theta(s)f$ whenever $j(a)=s\in H$.

The image of $x$ is the function on $J$ with value $\theta(s)f(\rho(a)x)$ at $s j(a)$ and zero off $Hj(L)$. If $s j(a)=t j(b)$, then $t^{-1}s=j(ba^{-1})$, so the hypothesis gives the same value in both decompositions. The proof chooses this linear map at each point and checks left covariance under $H$ and right translation by $j(L)$, using stability of the complement for the zero values. Evaluation at the identity recovers $f$. This internal argument is purely algebraic.
