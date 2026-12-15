# Characteristic height cutoff and Arthur truncation in rank one

`HeightCutoff` at radius $R$ consists of adelic points $x$ such that
$$
\alpha(H_0(\delta x))\le R\alpha(Y)\qquad(\delta\in G(F)).
$$
Here $Y$ is the direction of the Arthur truncation ray and $\alpha$ is the unique simple root. Suppose $\alpha(Y)>0$ and `CommonCuspHeight` holds with threshold $c$, as supplied by `exists_commonCuspHeight`. For $R\ge R_0$ with $R_0\alpha(Y)\ge c$, `truncation_heightCutoff` gives the pointwise formula for every left rational invariant function
$$
\Lambda^{RY}f(x)=
\begin{cases}
f(x)&x\text{ in the cutoff},\\
\Lambda^{R_0Y}f(x)&x\text{ outside}.
\end{cases}
$$

The full fundamental weight $W$ is positive wherever the simple root is positive by `fullWeight_pos_of_simple_pos`. For the converse, if $W(v)>0$ but $\alpha(v)\le 0$, the vector $W(v)Y-W(Y)v$ has positive root and zero weight. Thus `weight_pos_iff_root_pos` allows the truncation factors to be compared using just the simple root. Inside the cutoff all larger parameters give the same factors, and `truncationRay` eventually gives $f(x)$. Outside, there is a translate above the larger threshold. Every translate above the smaller threshold has that same height by `CommonCuspHeight`, giving identical factors for both parameters. This argument compares summands before summation.
