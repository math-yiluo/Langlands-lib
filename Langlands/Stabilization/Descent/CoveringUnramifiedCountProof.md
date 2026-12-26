# The unramified count by evaluation at Frobenius

`Langlands.Stabilization.Descent.coveringUnramifiedCount` proves `CoveringUnramifiedCountStatement`. This is the finite group calculation in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.4.2(ii), p. 798, immediately before and including (2). The finite groups contribute their orders in the measure formula VII.4.1(2), p. 796.

Write $\Gamma=\widehat{\mathbb Z}$ and let $\varphi$ be the image of $1\in\mathbb Z$ under `Langlands.Weil.frobenius`. The integral powers of $\varphi$ are dense by the profinite completion construction. Compactness gives density of the nonnegative powers as well. Two locally constant functions agreeing on those powers are equal, by continuity for the discrete topology on their target (`ext_lc`).

For a finite discrete abelian $\Gamma$-module $\Xi$ define $d(a)=a^{-1}\varphi(a)$. By induction on powers and density, $\ker d=\Xi^\Gamma$ (`fixed`). To compare the cokernel with cohomology, `value` takes a class to the image of the cocycle value at $\varphi$ in $\Xi/d(\Xi)$. Changing the representative by $a$ multiplies that value by $d(a)$, so this is well defined.

## Realizing a prescribed Frobenius value

For $a\in\Xi$, take the permutation $p(x)=a\,\varphi(x)$ of $\Xi$. Its integral powers give a homomorphism from $\mathbb Z$ into the finite permutation group. Equip that group with the discrete topology. It is compact and nonarchimedean, so `Langlands.Weil.profiniteIntegerLifting` extends the homomorphism to a locally constant homomorphism $F:\Gamma\to\operatorname{Perm}(\Xi)$ with $F(\varphi)=p$.

For each $x\in\Xi$, induction on nonnegative powers proves

$$
F(g)(x)=F(g)(1)\,g(x).
$$

Both sides are locally constant in $g$, so the equality holds on $\Gamma$. Setting $z(g)=F(g)(1)$ and using $F(gh)=F(g)F(h)$ gives $z(gh)=z(g)\,g(z(h))$. Thus $z$ is a locally constant cocycle with $z(\varphi)=a$ (`cocycle_exists`).

## Injectivity and counting

If two locally constant cocycles $z,t$ give the same value modulo $d(\Xi)$, choose $a$ with $t(\varphi)=a^{-1}z(\varphi)\varphi(a)$. The cocycle laws propagate this identity to all nonnegative powers, and local constancy extends it to all of $\Gamma$ (`determine`). This gives the equivalence of the two cocycles. Hence `value_bijective` identifies the set of continuous classes with $\Xi/d(\Xi)$, which is finite.

Counting the fibers of $d$ gives $|\ker d|\,|d(\Xi)|=|\Xi|$. Counting cosets gives $|\Xi/d(\Xi)|\,|d(\Xi)|=|\Xi|$. Cancelling the positive common factor yields the claimed equality of orders. Finally, in the exact sequence of the statement, $|Y|=|\Xi^\Gamma|\,|\operatorname{im}q|$ and $|Z|=|\operatorname{im}q|\,|H^1(\Gamma,\Xi)|$. The preceding equality proves $|Y|=|Z|$ (`four_terms`).

## Assembling the three conclusions

The theorem turns `value_bijective` into an equivalence between `LocallyConstantH1 ProfiniteIntegers Ξ` and $\Xi/d(\Xi)$. Finiteness of the cohomology group follows by injecting it into this finite quotient. The equality $|\Xi^\Gamma|=|H^1(\Gamma,\Xi)|$ follows by rewriting `unramifiedFixed Ξ` as $\ker d$ and applying the two counts above. The last conclusion is `four_terms` applied to the given exact sequence with this equality. The finite groups $Y$ and $Z$ may be nonabelian; the argument uses only the count $|\ker f|\,|\operatorname{im} f|$ equal to the order of the source, for the homomorphisms $i$, $q$ and $\delta$.
