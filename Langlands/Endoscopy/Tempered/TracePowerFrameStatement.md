# Trace powers and centralizer coordinates

`Langlands.Endoscopy.Tempered.TracePowerFrameStatement` is a derived
criterion for the differential and centralizer conditions in the regular
orbital comparison of [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189. Powers of a principal element give natural
centralizer coordinates, as in `SplitBC.SplitCentralizerStatement`.

Let $F$ be a complete nontrivially normed field of characteristic zero,
$Y$ a finite-dimensional normed space, $R$ a finite-dimensional normed
algebra and $i:Y\to R$ a continuous injective linear map. Let $t:R\to F$
be linear with $t(ab)=t(ba)$ and suppose $t(i(y)i(z))$ has zero left radical
on $Y$. For a finite index set $J$, choose integers $k_j\ge 0$ and elements
$u_j\in R$ commuting with $i(Y)$ such that $v_j(w)=u_j i(w)^{k_j}$ belongs
to $i(Y)$ for all $w$. Put $\chi_j(w)=t(u_j i(w)^{k_j+1})$.

There is a continuous family of linear maps $C_w:F^J\to Y$ with
$i(C_w b)=\sum_j b_j v_j(w)$. Fix $x$ with $[i(x),i(Y)]\subseteq i(Y)$
such that the $v_j(x)$ are independent and span the centralizer of $i(x)$
in $i(Y)$. Then $C_x$ is injective, and for all $w$ near $x$ its moving
counterpart $C_w$ has image the full centralizer in $Y$. The tuple $\chi$
has a surjective strict derivative $q$ at $x$ given by
$$
q(z)_j=(k_j+1)t(v_j(x)i(z)).
$$
Its kernel is the image of the continuous linear endomorphism of $Y$
represented by $[i(x),i(-)]$.
