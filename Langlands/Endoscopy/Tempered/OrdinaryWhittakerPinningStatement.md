# The Whittaker lowering vector in an ordinary context

`OrdinaryWhittakerPinningStatement` is a geometric step towards the use of
AGIKMS, Appendix D.3, proof of Lemma D.3.1, in the Kostant section argument.
It compares the displayed formula for the Whittaker nilpotent with
`Ngo.principalMinus` and the root coordinates of `Weighted.KostantRootMaps`.

Let $M,H$ be affine group schemes locally of finite type over a characteristic
zero field $F$ with algebraic closure $K$. Take an `OrdinaryContext` with
both ambient groups equal to $M$ and affine pinned torus on the quasi-split
side. Use its quasi-split pinning, with positive simple vectors $X_a$.
Suppose a rational Lie vector has geometric extension $Y$ in the sum of the
opposite simple spaces, with $\beta(X_a,Y)=1$ for every simple root. Here
$\beta$ is a geometric bilinear form satisfying
$\beta([h,x],y)=\beta(h,[x,y])$.

There are opposite simple vectors $y_a$ with $[X_a,y_a]=H_a$ for the coroot
tangents $H_a$. The nonzero pairings $b_a=\beta(X_a,y_a)$ transform under
Galois as the simple roots do and $Y=\sum_a b_a^{-1}y_a$. The positive
integral coefficients $c_a$ of the sum of positive coroots in the simple
coroots give a rational pinning with vectors $c_a b_a X_a$ and lowering
vector $Y$. Linked root maps exist and every such family has positive and
negative tangents $b_a X_a$ and $b_a^{-1} y_a$ respectively.

This pinning replaces `pinS` in the ordinary context, retaining the dual and
inner twist data. The set of rows is unchanged. The matching diagrams over
each pair of points are in bijection, preserving the source chart, intermediate
point and lift. The simply connected cover pinning `pinSC` is unchanged.
The statement makes no assertion about the absolute transfer factor.
