# The finite cocharacter quotient and its elementary relations

Kaletha, *Global rigid inner forms*, §3.7, pp. 44–45, uses the inclusion
$Y=X_*(T)\subseteq\bar Y=X_*(T/Z)$. In `CocharacterData Γ Y` the Lean
parameter `Y` denotes the **larger** group $\bar Y$, `inner` denotes the
image of the smaller one, and `act` preserves this image. No freeness or
finite index is needed for the elementary calculations here.

Take positions $X$ with a group action and chosen positions $D\subset X$.
At a finite level these are the places above $S$ and the chosen lifts.
Divisors are finitely supported functions with values in $\bar Y$.
`numerator D` imposes degree zero and membership in the smaller group at
every position outside $D$. Thus reduction modulo the smaller group has
support in $D$. The numerator need not be stable under the group action.

For $y$ in the smaller group, put
\[
 d_\sigma(x,y)=[\sigma x]\sigma y-[x]y.
\]
`relations` is spanned by $d_\sigma(x,y)-d_\sigma(z,y)$ together with
$d_\sigma(x,y)$ whenever $\sigma y=y$. Both kinds have degree zero and
coefficients in the smaller group. `plus D` is the image of the numerator
in the quotient of all divisors by these relations. `mk_mem_plus_iff`
shows that the preimage of this image is exactly the numerator.
`PlusTor D` takes the torsion subgroup.

`augmentation` is $I_\Gamma Y[X]_0$. Every generator $(\sigma-1)f$ is a
sum of the first kind of relation, by subtracting the differences at a
single base position and using $\sum f(x)=0$. Conversely the first kind
comes from the degree-zero divisor $[x]y-[z]y$. If each $\sigma$ fixes
some $z$, the second kind is the first kind with this $z$, since then
$d_\sigma(z,y)=0$. This proves `relations_eq_augmentation` under the fixed
point condition supplied at admissible levels by Condition 3.3.1(4).
Consequently this presentation recovers the quotient preceding Lemma 3.7.1
at such levels. The proof does not assume an identification of any
infinite-level quotient with a direct limit.
