# The transporter period annihilates the ordinary class weights

The class comparison and the restriction formula for the torus pairing can use the same degree congruence. For any ordinary chart realizing a character $w$, `Evaluates.pow_eq_of_modEq` shows that
$$
n\equiv 1\pmod{U.\mathrm{scalarPeriod}(b)}\quad\Longrightarrow\quad w(c)^n=w(c)
$$
for each rational class $c$. This follows from a norm computation on the Galois orbits used in `transporterModulus`.

## The norm computation

Let $x$ be the rational base point of a geometric orbit of $G$ with compatible action by $\Gamma$. Choose a transporter $g$ for the class $c$, and let $h$ be the chosen transporter for the class of $x$. The definition of this latter class gives $a\in G^\Gamma$ with $ax=hx$. Put $u=gh^{-1}$. Every $v$ in the finite orbit $\Gamma u$ satisfies $vax=gx$. Thus $t(v)=g^{-1}va$ belongs to the stabilizer of $x$.

For $z(\sigma)=g^{-1}\sigma(g)$ the identity
$$
\sigma(t(v))=z(\sigma)^{-1}t(\sigma v)
$$
holds in the stabilizer. Apply an equivariant homomorphism $e$ to a commutative coefficient group and multiply over the orbit. Writing $m=|\Gamma u|$ and $p=\prod_v e(t(v))$, one obtains $\sigma(p)=e(z(\sigma))^{-m}p$. Hence the $m$-th power of the image cocycle is cohomologous to the unit. `cocyclePower` forms the pointwise power and `mk_cocyclePower` proves by induction that its class is the corresponding power in abelian cohomology.

The orbit size $m$ divides `transporterModulus` because the product defining it includes the pair of $c$ and the base class. `LieClassPoints.invariant_pow` therefore kills the image of the locally constant class invariant by this modulus. For the Lie orbit one takes $e$ to be the centralizer equivalence. Applying the torus class isomorphism and the character on torsion coinvariants gives `classWeight_pow`. Since `classModulus` divides `scalarPeriod`, the desired congruence follows for the character evaluated in any ordinary chart.
