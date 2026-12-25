# Proof of inversion for the Weil comparison cocycle

`Langlands.Stabilization.Ordinary.Local.inverseWeilFactor` proves
[`InverseWeilFactorStatement`](InverseWeilFactor.md).

Fix the first section $n$. For a cochain $p:W\to T$ giving a
homomorphism $w\mapsto\iota(p(w))n(w)$, `liftProduct` moves the
second torus element past $n(g)$ by the prescribed action. Comparing
with the value at $gh$, `sectionError` gives
$$
n(g)n(h)n(gh)^{-1}
=\iota\left((p(g)\,{}^gp(h))^{-1}p(gh)\right).
$$
The left side has square one. Inverting $p$ inverts the right side,
so the equality still holds. Applying the product calculation again,
`inverseLift` constructs the homomorphism with torus part $p^{-1}$.

For the two input homomorphisms use $p=r$ and $q=r'b$ over the same
section $n$, since $n'=\iota(b)n$. Their section errors coincide.
Injectivity of $\iota$ and cancellation in $T$ give the cocycle law
for $a=qp^{-1}$ in `quotientLaw`. Continuity of $r,r',b$ gives
continuity of $a$.

Replacing the characters by their inverses in either finite product
inverts the product, including its gauge correction since that has
square one. The lift formed from $p^{-1}$ is therefore $\eta$. The
lift formed from $q^{-1}$ is $\eta'$ because
$$
\iota\big((r'b)^{-1}\big)n
=\iota(b)^{-2}\iota\big((r')^{-1}\big)n'.
$$
Their quotient has torus part $q^{-1}p=a^{-1}$. This is an equality
in the subgroup of continuous cocycles, where evaluation by any
character preserves inversion.

## Hypotheses

Injectivity of $\iota$ is used only in `quotientLaw`, to compare the
two section errors in $T$. The description of $C$ as the continuous
crossed homomorphisms puts $a$ in $C$. This uses continuity of both
products and of $b$, and the topological group structure of $T$. The
conjugation formula for $n$ and the condition that
$n(g)n(h)n(gh)^{-1}$ has square one give `inverseLift`. The second
section $n'$ enters only through $n'=\iota(b)n$. The gauge conditions
$s(w)^2=s'(w)^2=1$ make inverse $\chi$-data invert the products. The
formula $z=\iota(b)^{-2}$ identifies the second inverse lift with the
corrected one. The finite index set $I$, the groups $U_i$, the maps
$v_i$, the characters $\chi_i$ and the homomorphisms $D_i,D'_i$ are
arbitrary.
