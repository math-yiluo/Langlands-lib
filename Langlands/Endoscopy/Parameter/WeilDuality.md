# Conjugate duality on irreducible Weil classes

For a quadratic extension $E/F$ of $p$-adic fields, use the fixing subgroup in a common closure as $W_E$. The labels in the decomposition defining $r(\psi)$ in AGIKMS, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, §4.1, pp. 80–81, are isomorphism classes of irreducible representations. The type `IrreducibleBasis` here retains each positive dimension and the continuous irreducible class of that dimension.

For a lift $w$ outside $W_E$, `continuousAction` bundles $c(x)=w^{-1}xw$ as a continuous group equivalence. Its inverse is $x\mapsto w^2 c(x) w^{-2}$ since $c^2$ is conjugation by $w^{-2}$. The equivalence `conjugateDual` restricts along $c$ and takes the dual. `conjugateDual_class` gives this description after forgetting the rank and irreducibility data.

Restriction commutes with duality by the identity on the dual vector space. Moreover, for homomorphisms $f(x)=a^{-1}g(x)a$, the operator $\rho(a)$ intertwines the two restrictions of $\rho$. Taking $a=w^2$ after canceling the double dual proves `conjugateDual_involutive`. Taking $a\in W_E$ when replacing $w$ by $wa$ proves `conjugateDual_lift`, independence of the lift as an equivalence of classes. These results concern isomorphism classes and require no choice of invariant pairing.
