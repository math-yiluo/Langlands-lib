# Splitting by vanishing of the successive connecting maps

Let $X$ have finite type over a finite field or its algebraic closure, with
$\ell$ invertible. We give the noetherian topology explicitly. For a middle
cut at zero, `piece` is $H^i_p(K)[-i]$ in the category of bounded
constructible complexes. Write $t$ for middle perverse truncation and put
$A_i=t^{\le 0}(K[i])$. The condition `VanishingSteps` says that the last
arrow of the distinguished triangle

$$
t^{\le -1} A_i \longrightarrow A_i \longrightarrow H^i_p(K)
\longrightarrow (t^{\le -1} A_i)[1]
$$

is zero for every integer $i$. Computing after shift places the new piece
in degree zero.

`PerverseSplittingStatement` supplies a cut and asserts that under this
condition, for any lower and upper middle bounds $a,b$ on $K$, there exists
an isomorphism

$$
K \simeq \bigoplus_{i\in [a,b]\cap\mathbb Z} H^i_p(K)[-i].
$$

The isomorphism can depend on choices of sections. This internal criterion
isolates the formal step in Beilinson, Bernstein and Deligne, *Faisceaux
pervers*, Astérisque 100 (1982), proof of Theorem 5.4.5, p. 142. The theorem
there deduces vanishing after geometric base change using weights. Here the
vanishing is a hypothesis on $K$ itself.
