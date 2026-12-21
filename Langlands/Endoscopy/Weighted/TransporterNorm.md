# Descent of conjugacy from coprime transporter orbits

Let $G$ act on $X$, with a compatible action of $\Gamma$ by automorphisms
on $G$ and by permutations on $X$. Fix $x\in X^\Gamma$ with commutative
stabilizer $T$. For $g,h\in G$ suppose that $gx,hx$ are fixed by $\Gamma$.
The rational classes are the $G^\Gamma$-orbits of such endpoints.

`StableOrbit.rationalClass_eq_of_coprime` proves that $gx,hx$ have the same
rational class if the transporter from $hx$ to $gx$ contains two finite
$\Gamma$-orbits of coprime cardinalities. This is a direct norm argument
with the transporter cocycle convention of `StableOrbit`.

For a finite orbit $O$ in the transporter set, take the product
$a_O=\prod_{v\in O}g^{-1}vh$ in $T$. With $b_\sigma=g^{-1}\sigma(g)$
and $c_\sigma=h^{-1}\sigma(h)$, permuting the factors shows that

$$
  \sigma(a_O)=(b_\sigma^{-1}c_\sigma)^{|O|}a_O.
$$

For two such orbits take the product of their norms raised to Bézout
powers for their cardinalities. The resulting $z\in T$ satisfies
$\sigma(z)=b_\sigma^{-1}c_\sigma z$. Hence $gzh^{-1}$ is fixed and
carries $hx$ to $gx$.

For a finite list $r_i$ of representatives, `transporterModulus` is the
product over ordered pairs of the orbit sizes of $r_i r_j^{-1}$. It is
positive when the orbits in $G$ are finite. If a transporter between
two endpoints is fixed by a subgroup of index coprime to this modulus,
its orbit size divides the index, while the size of the orbit of
$r_i r_j^{-1}$ divides the modulus. `rationalClass_eq_of_index` applies
the two-orbit result.
