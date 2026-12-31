# The radical action at a real equisingular point

`EquisingularRadicalStatement` is a geometric step for the equisingular
formula in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.2, pp. 185–186, applied over the reals in V.1.3,
p. 474. It concerns any of the real parabolics `P` with Levi chart `D`.
Let `p` be a real point of the twisted Levi with full centralizer model `C`.
Assume that the Levi embedding identifies its neutral algebraic centralizer
with the neutral centralizer in the ambient group (`Equisingular D C`).

There is a family of algebraic automorphisms $\alpha_v$ of the unipotent
radical $U$ induced by twisted conjugation $\operatorname{Ad}(D(v))\theta$,
where $D(v)=j(v)z$. The fixed subgroup functor of $\alpha_p$ is trivial,
including on nonreduced test schemes. The action $(v,n)\mapsto\alpha_v^{-1}(n)$
on real points is jointly continuous. With $A_v$ the action on the Lie
algebra of $U$, the two real functions
\[
   v\longmapsto\det A_v,\qquad d(v)=\det(1-A_v^{-1})
\]
are continuous. The second is invariant under twisted Levi conjugation and
$d(p)\ne0$. Consequently the displacement stays nonsingular near $p$.

The fixed subgroup argument uses connectedness of unipotent groups in
characteristic zero and the trivial intersection of the Levi and radical.
It extends the fixed subgroup reasoning of `SimultaneousTransfer.RadicalFixed`
to the present centralizer condition. Exponential coordinates relate the
real action to its differential. No semisimplicity of $p$ or choice of root
spaces for the differential is required.
