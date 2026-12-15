# Conjugation by a quadratic Weil lift

Let $F$ be a finite extension of $\mathbb Q_p$ and $E$ a finite intermediate field in the fixed algebraic closure. Write $H=W_E$ for the subgroup of $W_F$ fixing $E$. A `QuadraticWeilLift F E` consists of a proof of $[E:F]=2$ and an element $w\in W_F\setminus H$. The construction realizes the convention of Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §2.2, equations (2.2.3)–(2.2.5). Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §1.5, p. 19, use $sxs^{-1}$, so take $s=w^{-1}$.

`nonempty_iff` uses `NonabelianSystem.DeligneHenniart.weilSubgroup_index` to identify the subgroup index with the field degree. Index two supplies an outside element, implies normality and puts $d=w^2$ in $H$. The action $c(x)=w^{-1}xw$ on $H$ is continuous by restriction of group operations. It preserves the complex norm character because this character restricts from $W_F$ and takes values in an abelian group. Multiplication in $W_F$ gives

$$
c(d)=d,\qquad c(c(x))=d^{-1}xd.
$$

Every other choice is uniquely $wa$ with $a\in H$. Indeed, $w^{-1}w'$ belongs to $H$ since both factors are outside, and uniqueness follows by cancellation. For `translate` by $a$, the new data satisfy

$$
c'(x)=a^{-1}c(x)a,\qquad d'=d\,c(a)a.
$$

The module proves these identities by comparison inside $W_F$. They concern the Weil factor alone. Conjugation on the additional $\mathrm{SL}_2$ factors of a parameter is trivial.
