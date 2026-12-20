# Elliptic tests on two small compact groups

`kpScaledTraceTest` proves `KPScaledTraceTestStatement` over a characteristic-zero nonarchimedean local field. Given $n>0$, a regular elliptic $q$ in $GL_{m+1}$, a neighborhood $W$ of one and a neighborhood $U$ of $q$, it gives a test supported in $U$ with strictly positive orbital integral at $q$ for compatible measures.

`EllipticTrace.IsScaledTest` requires the test to be a left translate of a character test $l$ on a compact open subgroup $H\subset W$. Another compact open subgroup $J$ carries a character test $f$. Both groups lie in the Iwahori radical, $J$ is the set of $n$th powers of elements of $H$, and $l(x)=f(x^n)$ for $x\in H$. Both character tests have vanishing constant terms.

## Proof and origin

This refines the construction in `KPEllipticTraceTest` by allowing the two subgroups to differ. Use the uniform directions of `kpEllipticTraceDirections` to choose a locally constant additive character $\psi$ that is nontrivial on a common trace value. In the scaled coordinates $X=t^{-1}(x-1)$, use $\eta(X)=\psi(\operatorname{tr}(qX))$. For sufficiently small nonzero $t$ the cross term in multiplication lies in the kernel of $\eta$. The resulting character is nontrivial on a suitable element of each conjugated proper unipotent radical, giving vanishing constant terms by translation.

Apply the construction at both $t$ and $nt$ and use `kpScaledPowerImage` for $\eta$. After shrinking the source subgroup, its translate by $q$ is contained in $U$. On the conjugacy class of $q$ the translated character test agrees with the indicator of that translate because conjugation preserves trace. Orbital positivity for the indicator proves the claim.
