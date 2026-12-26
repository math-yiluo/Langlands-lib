# Real duals under a character restriction with torsion kernel

Let $r : X\to Y$ be a homomorphism of abelian groups. Suppose its kernel is
torsion and its image has finite index $m$. Then
$r\otimes\mathbb Q$ is an isomorphism. Dually, composition with $r$ is a bijection
$\operatorname{Hom}(Y,\mathbb R)\to\operatorname{Hom}(X,\mathbb R)$. This
module makes that statement explicit. It is the version of
`Langlands.Global.AdelicGroupPoints.realCharacterDualRestrictionEquiv`
(module `Langlands.Global.CharacterRestrictionRealDual`) that allows a
torsion kernel. The source of a character restriction can then be a group
whose rational characters have torsion.

## Abstract part

* `realHom_eq_zero_of_mem_torsion`: a real additive map vanishes on torsion
  elements. Hence (`realHom_eq_of_map_eq`) it takes equal values at two points
  with the same image under $r$.
* `indexPreimage r y` is a chosen $x$ with $r(x) = m\,y$. It exists because a
  subgroup of index $m$ contains $m\,y$ (`map_indexPreimage`).
* `realHomExtend r hk l` is the functional $y\mapsto l(x)/m$ for $r(x) = m\,y$.
  It is additive and independent of the choice of $x$, by the previous point.
  `realHomExtend_comp` shows it restricts to $l$ along $r$, and
  `realHomExtend_restrict` shows it recovers a functional on $Y$ from its
  restriction. `realIndex_ne_zero` records $m\neq 0$ in $\mathbb R$.

## Character groups

For a morphism $i : H\to G$ of group schemes over $F$, restriction of rational
characters is `characterRestrict i`, from $X_F(G)$ to $X_F(H)$. Assume its
kernel is torsion. Then `realCharacterDualTorsionExtend` is the extension map
from `RealCharacterDual F G` to `RealCharacterDual F H`.
`continuous_realCharacterDualTorsionExtend` shows it is continuous for the
topologies of pointwise convergence: each coordinate is $1/m$ times
evaluation at one character. If moreover the image has finite index,
`realCharacterDualTorsionEquiv` is the continuous real-linear isomorphism
from `RealCharacterDual F H` to `RealCharacterDual F G`. Its forward map is
`realCharacterDualMap F H G i`, composition with the restriction
(`realCharacterDualTorsionEquiv_apply`), and its inverse is the extension.
