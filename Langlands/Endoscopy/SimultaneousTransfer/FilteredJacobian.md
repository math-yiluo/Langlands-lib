# Haar change of variables in filtered group coordinates

Let $V$ be a finite-dimensional space over a nonarchimedean local field $F$ with the module topology, locally compact and second countable. Let $E:V\to H$ be a homeomorphism onto a topological group with Borel measurable structure and Haar measure $\nu$. Suppose a descending filtration $W_0=V,\dots,W_r=0$ satisfies

$$m(x+s,y+t)-m(x,y)-(s+t)\in W_{i+1},\qquad s,t\in W_i,$$

where $m(x,y)=E^{-1}(E(x)E(y))$. The family is indexed by all natural numbers and stays zero after $r$.

## Transport to the group

`ParabolicChart.map_of_filtered` derives the group formula from `Langlands.Endoscopy.Weighted.unipotentBijection`. Let $\mu$ be additive Haar measure on $V$. Fix $v$. By the displayed inclusion with $s=0$, the map $x\mapsto m(v,x)$ is triangular along the filtration with linear part the identity. The cited theorem makes this map measure preserving. Since $E$ is onto, this proves left invariance of $E_*\mu$. It is finite on compact sets and positive on nonempty opens by the homeomorphism, hence Haar.

For a continuous self-map $f$ of $H$, suppose $T=E^{-1}fE$ satisfies

$$T(x+w)-T(x)-Aw\in W_{i+1}\qquad(w\in W_i)$$

for an injective linear endomorphism $A$ preserving each $W_i$. Applying the same theorem to $T$ and pushing through $E$ gives the factor $|\det A|_F^{-1}$, with the residue-normalized absolute value. Injectivity makes the determinant nonzero. The formula for $E_*\mu$ transfers to $\nu$ by `ParabolicChart.change_haar`.

## The two maps

`map_action_and_commutator` assumes that $E(-x)=E(x)^{-1}$. Let $\varphi$ be a topological group automorphism represented by $A$ in these coordinates, and let its inverse be represented by $B$. Assume $A(W_i)=W_i$. The coordinate identities imply that $A$ is injective and $AB=1$, hence $B$ preserves the filtration. Applying the group formula to $\varphi$ gives the inverse absolute determinant of $A$.

If $A$ fixes only zero, $D=1-B$ is injective, since $x=Bx$ implies $Ax=x$. In coordinates the map $u\mapsto\varphi^{-1}(u^{-1})u$ is $x\mapsto m(-Bx,x)$. For an increment $w\in W_i$ the product inclusion with $s=-Bw$ and $t=w$ gives the required congruence with linear part $D$. The group formula now gives the factor $|\det D|_F^{-1}$ and positivity of $|\det D|_F$.
