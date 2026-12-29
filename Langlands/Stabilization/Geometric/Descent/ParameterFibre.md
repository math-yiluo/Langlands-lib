# Twists on the fibre of Weyl classes

This is the common-torus calculation of Arthur, *A stable trace formula II. Global descent formulas*, Proposition 3.1(ii)–(iii) and the passage from (6.4) to (6.5), pp. 76–78. It combines the continuous cochain lifting criterion with the Weyl subgroups of `ParameterWeyl`.

Use the data of `WeylData` and a map $f:A\to B$ of smooth centre representations. Write $K$ for `twists f` and $S\subset K$ for the image of `shift`. For a one-cocycle $a$ with values in $B$, `Fibre` is the image of `lifts f a` in $(B/f(A))/S$. By `project_eq_iff`, two representatives give the same image exactly when their translates of the torus parameter are related modulo the ambient centre by a Weyl element in `rational`. This is the equivalence relation from the fixed Weyl cosets. The fibre is nonempty exactly when a lift exists.

Translation by $K$ preserves the fibre because the lifts before taking Weyl classes form a coset whenever nonempty. The same coset criterion proves transitivity. Two translations agree at a point exactly when their difference belongs to $S$, so every stabilizer is $S$. After choosing a base point $x$, one translation to each point splits the orbit map as a bijection $K\simeq\text{Fibre}\times S$. Thus for finite $K$,

$$
\sum_y |S|v(y)=\sum_{k\in K} v(k+x).
$$

For a finite Weyl group the subgroup count `WeylData.order` gives the reciprocal identity `weight` of p. 76. Writing $o_x,c_x,o_y$ for the orders of `pairOuter`, `components`, `descendantOuter`, respectively, `weighted_sum` combines this with character orthogonality. If $v(k+x)=v(x)\chi(k)$ for the inverse obstruction character $\chi$, the sum of $o_x^{-1}c_x^{-1}v(y)$ over the fibre is $o_y^{-1}v(x)|K|$ for the trivial character and zero otherwise. Lean writes the trivial additive character as zero.

The transformation law is a hypothesis. The results concern the explicit Weyl model and do not establish the geometric comparison with isomorphism classes of global endoscopic data.
