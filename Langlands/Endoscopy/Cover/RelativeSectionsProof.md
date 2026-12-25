# Comparing the sections in a common L-group

`relativeSections` proves `RelativeSectionsStatement`, the comparison in
Kaletha, *Covers of reductive groups and functoriality*, Construction 3.3.1,
pp. 53–54, after identification on the common dual torus.

Write $g_w=g(1,w)$ and $h_w=h(1,w)$. In either pullback the point $(x,w)$
factors as $(x,1)(1,w)$. Consequently $g(x,w)=j(x)g_w$, and multiplication
in the pullback gives $g_w j(x)=j({}^w x)g_w$. These facts also give
injectivity of $g$ by first projecting to $W$. The same formulas hold for
$h$. Thus $h_w g_w^{-1}$ centralizes the dual torus and lies in the kernel
over $W$. The centralizer hypothesis gives $h_w g_w^{-1}=j(k(w))$, and the
topological embedding hypothesis gives continuity of $k$.

Compare the products of the images of $(1,w)$ and $(1,v)$ in the two
pullbacks. Cancelling $g$ and reading the left coordinate gives
$$
t_H(w,v) k(wv)=k(w)\,{}^w k(v)\,t_G(w,v)
$$
with the cocycles pulled back to $W$. This is the cochain equation for
$t_r/t_x$. Translation by $k(w)$ in the first coordinate has continuous
inverse given by translation by $k(w)^{-1}$. Its composite with $g$ is $h$,
so injectivity of $g$ gives both multiplicativity and uniqueness.

Conjugating the sections by $j(a)$ and $j(b)$ changes the parameter to
$d k(w)\,{}^w d^{-1}$ with $d=b/a$. Continuity of the last factor follows
by writing its image under $j$ as $g_w j(d^{-1})g_w^{-1}$. Check the
cochain equation directly. Uniqueness follows by cancellation and
injectivity of $j$. Finally the quotient of the new and old parameters is
an ordinary principal cocycle. The cohomology condition in
`IsOrdinaryTorusLLC` sends it to $1$. `WeilEvaluationStatement` then
preserves every evaluation by its product law. Apply the existence and
uniqueness clause of `RelativeCharacterStatement` for the original parameter.
