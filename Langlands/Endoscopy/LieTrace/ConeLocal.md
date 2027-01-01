# Local extension by descending adjoint rank

`Cone.all_points` proves the common induction used for both parts of `ConeExtensionStatement`. Assume the Killing form is nondegenerate and take the reference measure $\rho$ to be either additive Haar measure $\mu$ or zero. Write $D$ for the distribution, $E$ for the defect and $c$ for the dilation coefficient. Assume `InnerActions` for $D$, the dilation bound, local densities for $E$ everywhere and local densities for $D$ off the triple cone, all densities being relative to $\rho$.

## From the chart to a pair of isometries

At $z$ on the cone, `point` equips the finite-dimensional space with the ultrametric norm induced from the maximum norm in basis coordinates. The topology is the given module topology. Use `grade` to get $P=\operatorname{im}(\operatorname{ad}z)$, a complement $W$, and the compatible actions $A=t^2g$ and $H$ on the ambient space and slice. The negative of a linear right inverse of $\operatorname{ad}z:Y\to P$ gives $j$ satisfying $[jp,z]=p$.

In `slice` take the chart from `transverse`. Near zero it has the formula

$$\varphi(p,w)=k(z+w),\qquad k=\exp(\operatorname{ad}(jp)).$$

The property carried by `exp_pair` consists of invariance of $D$ and realization by a Lie equivalence. This follows from the small exponential clause of `InnerActions`, by matching powers of the continuous and algebraic adjoint operators. Since $A[x,y]=[gx,Ay]$, `exp_pair` also gives an isometry $l=\exp(\operatorname{ad}(g(jp)))$ preserving $D$, with $Ak=lA$. On a sufficiently small neighborhood the chart formula holds both at $(p,w)$ and at $(p,Hw)$. There

$$A\varphi(p,w)=l(z+Hw),\qquad \varphi(p,Hw)=k(z+Hw).$$

These identities give the pointwise comparison in `box`. Each eigenvalue $t^{2+m_i}$ has norm below one since $t^n\to 0$.

The triple multiplier satisfies $D(f\circ g)=uD(f)$. Applying this to $f\circ A^{-1}$ yields $D(f\circ A^{-1})=u^{-1}(E(f)+cD(f))$ by the square-dilation identity. The two Haar factors and `factors` from `ConeGrade` provide exactly the scalar relation and contraction bound for `box`.

## The induction

Use well-founded induction on $d-\operatorname{rank}(\operatorname{ad}z)$. For $w\ne 0$ sufficiently small, if $k(z+w)$ is on the cone then $z+w$ is on the cone by `map_cone` applied to the inverse Lie equivalence. The rank jump in `grade` and invariance of adjoint rank under a Lie equivalence (`rank_ad_map`) give a strictly smaller induction parameter at $k(z+w)$. Points outside the cone already have densities by hypothesis. These two cases give the punctured-slice premise of `slice`, so the box argument supplies the density at $z$.
