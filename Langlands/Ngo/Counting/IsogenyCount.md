# Point counts under a finite surjective homomorphism

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.8.5, p. 165, uses equality of rational point counts of isogenous abelian varieties to compare traces over the transverse locus. This module gives a double counting argument for that equality and for the corresponding comparison of connected smooth affine groups, useful in comparing the volumes of integral groups in §1.12. All homomorphisms in the finite field results are defined over the given finite field $k$.

## Counting lifts

Suppose $q:G\to H$ is a surjective homomorphism of abstract groups with finite kernel $D$ and $qF=Tq$ for automorphisms $F,T$. Assume $x\mapsto x F(x)^{-1}$ is surjective. Consider the lifts $X=\{x\in G:T(qx)=qx\}$.

* `fixedLiftEquiv` chooses a lift $s(t)$ for each $t$ in $H$. The map $x\mapsto (x s(qx)^{-1},qx)$ identifies $X$ with $D\times H^T$.
* `langLiftEquiv` chooses $r(d)$ with $r(d) F(r(d))^{-1}=d$. The Lang value $d=x F(x)^{-1}$ belongs to $D$ precisely on $X$. There $r(d)^{-1}x$ is fixed by $F$. This gives an equivalence with $D\times G^F$, with inverse $(d,y)\mapsto r(d)y$.

`card_fixed_of_lang` cancels the common positive factor $|D|$ in the two `Nat.card` products. Neither commutativity nor surjectivity on fixed points is required.

## Geometric points

`fixedPointEquiv` uses `finiteFieldPoint` to identify rational points with fixed points of geometric Frobenius on points over an algebraic closure. In `card_rationalPoints_of_lang`, a finite surjective homomorphism of group schemes induces a surjection on geometric points by algebraically closed point lifting. Its scheme kernel is finite by pullback, so the geometric kernel is finite by `kernelPointsEquiv` and `finite_ringPoint_of_isFinite`. Frobenius commutes with postcomposition. Thus Lang surjectivity on the source suffices for equality of rational point counts.

`card_rationalPoints_of_commutative` uses `commutativeLang` for connected commutative sources of finite type. `card_rationalPoints_of_smooth` uses `exists_eq_inv_mul_frobenius` for smooth connected affine sources. In the latter case, with arithmetic Frobenius $a$ and geometric Frobenius $F$, solve $x^{-1}=y^{-1}a(y)$. Then $z=a(y)^{-1}$ satisfies $z F(z)^{-1}=x$. No étaleness assumption on the finite map enters the proof.
