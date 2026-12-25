# Proof of the kernel formula

`endoscopicIndexLaws` proves `EndoscopicIndexLaws`: the center calculation of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.12(1)–(2), pp. 230–231, in the common torus coordinates of `EndoscopicIndex`, together with the coefficient identities of II.1.10 and II.2.5. Write $A=M\cap M'$ and $B=G\cap G'$, and recall that `H.relIndex K` is the index $[K:H\cap K]$, with $0$ for an infinite index. Thus $c_G=[G':B]$ and $c_M=[M':A]$.

The center part uses three lemmas, all assuming $G\le M$, $G'\le M'$ and $AG'=M'$ where they need them.

1. `centerQuotientMap_surjective`. To lift a class in $M'/G'$, choose a representative $x$. By the product hypothesis $AG'=M'$, $x=yw$ for $y\in A$ and $w\in G'$. The class of $y$ in $A/B$ maps to the class of $x$, since $y^{-1}x=w\in G'$.
2. `centerQuotientMap_kernel`. The kernel of the induced homomorphism $\varphi$ is the image of $A\cap G'$ under the projection from $A$ to $A/B$ (`QuotientGroup.ker_map`). By `Subgroup.relIndex_ker`, the order of that image is the index of the kernel $B$ of the projection, so $|\ker\varphi|=[A\cap G':B]$. This lemma needs no hypothesis.
3. `centerIndex_mul`. Since $B\le A\cap G'$, `Subgroup.relIndex_inf_mul_relIndex` gives $[A\cap G':B]\,[G':A\cap G']=[G':B]$. The product hypothesis identifies the second factor with $[M':A]$ by `Subgroup.relIndex_sup_left`. Thus $c_G=|\ker\varphi|\,c_M$.

All three are identities of natural numbers, valid also when an index is infinite. For the reciprocal formula, a nonzero $c_G=|\ker\varphi|\,c_M$ makes $c_M$ nonzero. Canceling $c_M$ in $c_M/(|\ker\varphi|\,c_M)$ over the complex numbers gives $|\ker\varphi|^{-1}$.

The first three conjuncts of `EndoscopicIndexLaws` follow from the definition of `endoscopicFactor`. The nonelliptic factor is zero by definition. At Levi index one the factor $1/g$ equals $g^{-1}$, which is II.1.10. For the coefficient identity of II.2.5, the nonelliptic top case has zero on both sides. In the elliptic case the middle datum is elliptic as well, both factors are index ratios, and $m/g=(m/l)(l/g)$ since the intermediate index $l$ is nonzero.
