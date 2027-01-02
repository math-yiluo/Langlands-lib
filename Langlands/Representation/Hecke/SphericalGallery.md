# Normalized products along galleries with one repeated wall

`Gallery` records properties of a group indexing chambers from a fixed chamber. Each pair has a finite set of separating reflections. Left multiplication conjugates these sets, and the set between the two endpoints of a concatenated path is the symmetric difference of the two sets. A nontrivial element admits a first separating simple reflection. Here a simple reflection is an involution whose separating set consists of itself.

The length is the cardinality of the separating set from the identity. Counting the union and intersection gives

$$\ell(xy)+2|\operatorname{cross}(1,x)\cap\operatorname{cross}(x,xy)|=\ell(x)+\ell(y).$$

The first step property shortens a nonidentity element by one. Applied to its inverse, it also supplies a last step.

`Rules` assumes a family $N$ in a complex algebra with $N_1=1$, the simple quadratic relation $N_s^2=1+cN_s$, and right multiplication by $N_s$ along a length increase. Induction removing the last step gives multiplicativity on length-additive pairs. The quadratic relation gives the simple inverse $N_s-c$ and the right multiplication rule at a descent. All $N_x$ are units by induction.

`Rules.fold` computes a product $N_x N_y$ for which the concatenated length drops by two, a separating wall $r$ for $x$ disappears, and $rxy$ has length $\ell(x)+\ell(y)-1$. Move the first step $s$ of $y=st$ to $x$. In the increasing case the wall $r$ still separates and induction applies. At a descent the pair $xs,t$ is length-additive. Thus the wall $r$ must be $xsx^{-1}$ since every other separating wall for $x$ persists to $xy$. Now $rxy=xt$ and this pair too is length-additive. The descent formula gives $N_{xy}+cN_{rxy}$.

`Rules.wall` specializes to $x=y=w$, $ws=t$, $w^2=b^2$, $rw^2=bw$, with the single repeated wall $r$. The additive products $bb$ and $bw$ and the counting identity give the required length after folding. Right multiplication by $N_s$ and substitution of the inverse $S=N_s-c$ yield

$$N_t S N_t=N_b^2 S+c(N_b^2+N_bN_t).$$

This is a direct algebraic derivation of the relation used in `SphericalTranslation`.
