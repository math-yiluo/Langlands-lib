# Proof of vanishing by character extension

`Langlands.Stabilization.Descent.descentVanishing` proves
`Langlands.Stabilization.Descent.DescentVanishingStatement` by the two finite
character sums of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.7.4 and VII.7.8, followed by the extension of a character
in VII.7.9. The proof uses only the hypotheses of the statement and
`Langlands.Topology.exists_continuous_complex_character_of_open_map`.

## The finite character sum

For a finite group $A$, a character $\chi:A\to\mathbb C^\times$ and a vector
$z$ of a complex module, left translation by $y$ permutes the sum
$\sum_x\chi(x)z$ and multiplies it by $\chi(y)$. The private helper
`trivial_of_sum_ne_zero` cancels the nonzero sum to get $\chi(y)=1$: a
character whose sum against a vector is nonzero is trivial.

## The inner sums (VII.7.4)

If the double average `descentAverage a` is nonzero, some summand over
$d\in D$ is nonzero, hence so is the inner sum
$\sum_u\sigma_d(u)z(d)$, and $z(d)\ne0$. The private helper
`agree_of_average_ne_zero` applies `trivial_of_sum_ne_zero` to $\sigma_d$, so
$\sigma_d$ is trivial and the two characters $\omega$ and $\omega_H$ agree on
the lifts $s(d,u)$. Cancelling $z(d)$ in the equivariance hypothesis shows that
they agree on `V`; they agree on `M` by hypothesis. Their equalizer
`ω.eqLocus ωH` is a subgroup containing `M`, `V` and the lifts, which generate
the group, so $\omega=\omega_H$.

## The outer sum (VII.7.8)

With $\omega=\omega_H$ every $\sigma_d$ is trivial, so each normalized inner
average equals $z(d)$; this uses that every finite group $U_d$ is nonempty, so
$\lvert U_d\rvert$ is invertible in $\mathbb C$. Hence the double average is
$\sum_d z(d)$. The hypothesis for equal characters supplies a continuous
character $\eta$ of $T$ with the three restrictions $\omega_1$, $\omega_2$, $1$
along $i_1,i_2,i_3$ and the identity
$z(d)=\eta(q_\infty(e(d)))^{-1}z_0$ of VII.7.8(5). Reindexing by the bijection
$e:D\simeq A$ turns $\sum_d z(d)$ into the sum of the inverse of the character
$\eta\circ q_\infty$ of $A$ acting on $z_0$. Since this sum is nonzero,
`trivial_of_sum_ne_zero` makes $\eta\circ q_\infty$ trivial, so $z(d)=z_0$ for
every $d$.

## Extension and duality (VII.7.9)

By exactness, the image of $q_\infty$ is the kernel of $q_0$, so $\eta$ kills
the kernel of $q_0$. Since $q_0$ is a continuous open homomorphism,
`Langlands.Topology.exists_continuous_complex_character_of_open_map` gives a
continuous character $\psi$ of $Q$ with $\psi\circ q_0=\eta$. Surjectivity of
`dual` gives a parameter $b$ with `dual b = ψ`. Rewriting $\eta$ as
$\psi\circ q_0$ in the three restrictions shows that the character of $b$ has
the prescribed restrictions along $q_0 i_j$, so by the last hypothesis $b$ is
$p(j)$ for some $j\in J$. This proves the first conclusion.

The second conclusion is its contrapositive: if $J$ is empty, the nonvanishing
of the double average would produce a member of $J$, so the average vanishes.
