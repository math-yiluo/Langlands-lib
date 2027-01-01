# Weights and volume factors at a triple

Let $Y$ have dimension $d$ over the local field $F$, with nondegenerate Killing form. For $z$ in `tripleCone Y` write $P=\operatorname{im}(\operatorname{ad}z)$ and $r=\dim P$. In positive dimension, `rank_lt` gives $r<d$. This is immediate for $z=0$, while a nonzero $z$ itself gives a nonzero vector in the kernel. The cone is preserved by Lie equivalences, as `map_cone` checks by transporting the three bracket identities of a triple.

## The two actions

Let $t\in F^\times$. When $z$ is the raising element of a triple $(h,z,f)$, `grade` uses `normalSlice` to choose a complement $W$ of $P$ with basis $v_i$ of $h$-weights $-m_i$, where $m_i\ge 0$. By `LieKernel.CartanSaturation.transverse_weight_sum`, $\sum_i m_i=r$. From `InnerActions` take the automorphism $g$ for parameter $t^{-1}$ and the multiplier $u$ of modulus one. Define

$$A=t^2g,\qquad H v_i=t^{2+m_i}v_i.$$

The weight of $z$ is two. Thus $Az=z$ and $A(z+w)=z+Hw$ by the basis calculation. Near zero in $W$, a nonzero $w$ with $z+w$ on the cone gives a strict increase of adjoint rank. Indeed one may exclude $z+w=0$ by shrinking the neighborhood, then apply the rank conclusion of `normalSlice`.

For $z=0$ use $W=Y$, all $m_i=0$, $g=1$ and $u=1$. Invariance under the identity is automatic. Any nonzero point on the cone has positive adjoint rank because its bracket with the lowering element gives the nonzero Cartan element of its triple.

## Moduli

`det_sq` writes invariance of the Killing form as $G^{\mathsf T}KG=K$ and cancels the nonzero determinant of $K$. Thus $(\det g)^2=1$ and its positive Haar modulus is one. Put $q=\operatorname{distribHaarChar}_F(t)$. By `map_linearEquiv_addHaar`, `ambient_map` obtains the factor $q^{2d}$ for pushing additive Haar measure by $A^{-1}$. For the product map $C=1_P\times H$, `det_dilate` gives $\det C=t^{2d-r}$ since $2\dim W+\sum_i m_i=2d-r$. Hence `transverse_map` gives the factor $q^{2d-r}$ for pushforward by $C^{-1}$.

`factors` uses `Tempered.GermDilation.tendsToZero` on $t^n\to 0$ to get $0<q<1$. Viewing $q$ as a complex number, set $B=q^{-r}u^{-1}$. The required identity and strict inequality are

$$q^{2d}B=q^{2d-r}u^{-1},\qquad |Bc|\le q^{d-r}<1$$

when $|c|\le q^d$. The strict rank bound is what allows equality in the hypothesis on $|c|$.
