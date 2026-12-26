# Decomposing symmetric Hecke tests

`restrictedHecke` proves `RestrictedHeckeStatement`. It preserves membership in the symmetric Hecke space throughout the decomposition.

For a fixed test $f$ and finite place $p$, `finiteSections` uses the spanning part of `StandardModel.FinitePlaceProductStatement` to put all the local slices into one finite-dimensional space $W$ of local tests. On a single product the line spanned by the local factor suffices. Addition takes the sum of the two spaces. The one-place splitting needed here comes from `FiniteSlicesStatement` and `PlaceTestsStatement`.

Apply `NormalizedIntertwining.Archimedean.exists_evaluationCoordinates` to $W$. This linear algebra result works on any underlying set. It gives points $z_i$ and functions $e_i\in W$ with $u=\sum_i u(z_i)e_i$ for every $u\in W$. Consequently `sample` expands $f$ in products of $e_i$ with actual complementary slices of $f$ at $z_i$. Splitting puts each product in the same symmetric space.

Write $[a_S,x^S]$ for the adele obtained by replacing the components of $x$ on $S$ by those of $a$. This is `freeze S a x`. The induction `finiteSample` shows that any submodule containing all symmetric tests of the form
$$
 x\longmapsto \left(\prod_{p\in S}v_p(x_p)\right)f([a_S,x^S])
$$
contains $f$. In the induction step, evaluating a one-place product with other places fixed leaves its new local factor unchanged. The two replacements combine by `freeze_insert`.

Choose a compact set supporting $f$ modulo the central subgroup. By `Covers` and `HeckeLevelsStatement`, every sufficiently large $S$ puts this set inside the level outside $S$ and makes $f$ invariant on the left by the outside subgroup. If the frozen test is nonzero at $x$, write the corresponding adele as a compact representative times a central element. Remove the infinite and $S$ components of that central element using the separation hypotheses. This gives an `OutsideShift` for $x$.

For any such shift $z$, the frozen adele is $k b z$, where $b$ has components $x_\infty$ at infinity, $a_p$ on $S$ and $1$ elsewhere, and $k$ belongs to the outside subgroup. Thus its value under $f$ is $f(b)\chi(z)^{-1}$ by left invariance and central equivariance. If no shift exists the value is zero. This proves `recover_outside` for the shift selected by `outsideValue`. The function of $x_\infty$ given by $f(b)$ is a joint infinite slice. The desired spanning assertion follows by applying `finiteSample` to the span of restricted products.
