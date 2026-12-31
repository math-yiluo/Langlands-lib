# Nonabelian factorization of the conjugating element

`descentPrimitive` proves `DescentPrimitiveStatement`, the pointed cohomology argument in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.9, pp. 866–867. Write $\partial_\sigma v=v\sigma(v)^{-1}$, $c_\sigma=\partial_\sigma x$ and $Y_\sigma=\beta_\sigma^{-1}c_\sigma$.

## Centrality and the quotient cocycle

Put $T_\sigma(b)=Y_\sigma\sigma(b)Y_\sigma^{-1}$. Substituting $u_\sigma=j(\beta_\sigma)\partial_\sigma g$ in (12), `twists` gives

$$j(T_\sigma(b))=\partial_\sigma g\,\sigma(j(b))\,(\partial_\sigma g)^{-1}.$$

Since $\partial g$ is a cocycle, $j(T_\sigma(T_\tau(b)))=j(T_{\sigma\tau}(b))$. The left side is conjugation of the right side by $j(d)$, where $d=Y_\sigma\sigma(Y_\tau)Y_{\sigma\tau}^{-1}$. In `central`, substituting $T_{\sigma\tau}^{-1}(b)$ shows that $j(d)$ commutes with every $j(b)$. The centre detection hypothesis in `Points` gives $d\in Z(B)$ even if $j$ has a kernel.

Expanding $Y$ gives $d^{-1}=\beta_{\sigma\tau}^{-1}c_\sigma\sigma(\beta_\tau)c_\sigma^{-1}\beta_\sigma$, which is geometric by `Comparison`. Thus $d\in\ker p$. The lemma `quotient_cocycle` obtains the cocycle $p(Y_\sigma)$ in $C$. Its local constancy follows from that of $\beta$ and of the orbit map of $p(x)$, using equivariance of $p$.

## The two cohomology inputs

`lift_cochain` applies the assumed surjectivity on locally constant pointed cohomology to the projected class. Equality with a class from $T$ gives a conjugating element in $C$. Lifting it through $p$ yields $a\in B$ for which $a^{-1}Y_\sigma\sigma(a)$ is geometric, by the inverse image condition in `Points`. Since $x$ is geometric, so is $b_\sigma=a^{-1}Y_\sigma\sigma(a)c_\sigma^{-1}$. Using (12) again, `lift_boundary` gives (13) in the form

$$\partial_\sigma y=j(b_\sigma)u_\sigma,\qquad y=j(a)^{-1}g.$$

Both factors are geometric in $A$. Writing $i$ for `ambient.j`, `factor_neutral` takes the locally constant class in $S$ of the cocycle lifting $\partial y$ through $i$. Its ambient class is neutral since $\partial y$ is a coboundary. By the neutral kernel hypothesis the class in $S$ is neutral as well. It follows that $y=i(r)h$ for some $r\in S$ and $h\in A^\Gamma$. This gives $g=j(a)i(r)h$. Substitution in (13) cancels $h$ and yields the inner correction $u_\sigma\sigma(i(r))i(r)^{-1}=j(b_\sigma^{-1})$.
