# Separating one place in the adelic Haar norm

`AdelicSlicesStatement` assumes `CompactSlicesStatement` and `SliceL1Statement`. Let $G$ be an affine group scheme locally of finite type over a number field $F$. For a place $v$ and a continuous compactly supported complex function $f$ on the adelic points of $G$, it asserts that one can approximate $f$ arbitrarily closely in the Haar $L¹$ norm by finite linear combinations of functions

$$ t \longmapsto f(\operatorname{splice}_v(t,y)) f(\operatorname{splice}_v(x,t)). $$

Here the splice uses the $v$ coordinate of its first argument and all other coordinates of its second argument. The operation is `HeckeData.sliceProduct`, so that bounds on this operation can be applied separately for symmetric Hecke tests. No bounds or symmetry on the input are needed in this statement.

This internal reduction uses the splitting of the adelic group as a product of one local group and its complementary subgroup and uniqueness of Haar measure up to a scalar. Its application is to restricted Hecke tests in the comparisons motivated by Arthur, §1.5, Theorem 1.5.2 and (1.5.3)–(1.5.5), and Mok, §2.5, Theorem 2.5.2 and (2.5.1)–(2.5.8).
