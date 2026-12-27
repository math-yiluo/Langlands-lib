# Nonabelian descent of the conjugating element

`DescentPrimitiveStatement` isolates the pointed cohomology argument in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.9, pp. 866–867, from (12) to (13) and the factorization immediately following it.

## Groups and actions

`A` and `B` model the geometric adelic points of the simply connected covers of the ambient group and centralizer respectively. The action on `A` is natural, and the action on `B` is the quasi-split action. The subgroup `geometric` in `B` models points over $\bar F$. The quotient `p` to `C` kills exactly the intersection of this subgroup with the centre. `ambient` includes the geometric points `S` in `A`, while `quotient` includes their centralizer analogues modulo the geometric centre, denoted by `T`, in `C`.

`Points` specifies how these subgroups and the quotient interact. In particular, the map $j:B\to A$ sends geometric points to geometric points. If $j(b)$ commutes with the whole image of $j$, the hypothesis gives $b\in Z(B)$. This permits a central kernel for $j$.

## Cocycles and factorization

Write $c_\sigma=x\,\sigma(x)^{-1}$ for the coboundary of the geometric Weyl lift, and $Y_\sigma=\beta_\sigma^{-1}c_\sigma$ for the cochain denoted by $\bar X$ in the text. `u` stands for the **product** $X(\sigma)u_{E^*}(\sigma)$. `Comparison` assumes the action identity (12), the geometricity and formula for this product, and geometricity of the differential of $\beta$ for the action twisted by $c$. The latter is written in the order $\beta_{\sigma\tau}^{-1}c_\sigma\sigma(\beta_\tau)c_\sigma^{-1}\beta_\sigma$, which in the torus is the usual differential.

The first conclusions put the defect $Y_\sigma\sigma(Y_\tau)Y_{\sigma\tau}^{-1}$ in the geometric centre and construct the locally constant cocycle in `C`. The further conclusions use `Principles`, namely the surjectivity on pointed cohomology for `quotient` and triviality of the neutral kernel for `ambient`. These are the arithmetic inputs cited by MW as [46, Théorème 2.2] and [51, 1.6.9].

There exist $a\in B$, $r\in S$ and a fixed point $h\in A^\Gamma$ with $g=j(a)\,\mathrm{ambient}(r)h$. The translated cochain $a^{-1}Y_\sigma\sigma(a)$ is geometric. The boundary of $j(a)^{-1}g$ belongs to the left coset of $u_\sigma$ by the image of the geometric centralizer, as in (13). The last formula exhibits the geometric inner correction used in the proof of (14).

Construction of the actions and lifts, the two arithmetic principles and the final localization at the places are separate from this implication.
