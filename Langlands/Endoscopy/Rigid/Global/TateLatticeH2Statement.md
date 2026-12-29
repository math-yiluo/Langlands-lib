# Relative degree-two Tate duality on lattices

`TateLatticeH2Statement` is the surjectivity consequence of the torus
isomorphism in T. Kaletha, *Global rigid inner forms and multiplicities of
discrete automorphic representations*, `kaletha-global-rigid-inner-forms-2018`,
PDF SHA-256 `01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
§3.1, pp. 11–12, (3.1) in degree two. It allows enlargement of the set of
places and uses full idèles as in [TateCanonical](TateCanonical.md).

Let $E/F$ be the field at an admissible index, $Q$ its Galois group,
and $X$ a finite free integral lattice with $Q$-action, viewed as the
**character** lattice of a torus split over $E$. Let $a$ be a normalized
two-cocycle with values in $\operatorname{Hom}(X,E^\times)$, with action
$(qf)(x)=q(f(q^{-1}x))$. The assertion gives a finite enlargement $S$
keeping the index admissible and the field and exponent fixed. For every
fundamental simultaneous cocycle $c$ at this enlarged index there are
an equivariant homomorphism $d:X\to\mathbb Z[S_E]_0$ and a one-cochain $t$
in the same coefficients as $a$ satisfying
$$
a(q,r)(x)=(\partial t)(q,r)(x)\prod_{w\in S_E}
\left(\frac{c(q,r)_w}{c(q,r)_b}\right)^{d(x)_w}.
$$
The ratios stand for the unique generators in $E^\times$ of these
principal idèles. Degree zero gives the formula for every reference $b$.

To see the relation with (3.1), take enough places for the finitely many
values of $a$ on a basis to be $S$-units, closing the set under places over
the same rational prime. Admissibility persists by `Index.Admissible.enlarge`.
For $Y=X^\vee$ the degree-zero Tate group of $Y[S_E]_0$ is the quotient of
the equivariant maps $d$ by norms. The right side of (3.1) in degree two
uses the $S$-unit coefficients. Taking a representative $d$ of a preimage
and applying the inclusion of the $S$-idèles into the full idèles gives the
displayed comparison. Indeed, the simultaneous class so extended still
has the prescribed global and local components, hence agrees with the
class of $c$ by `Index.TateCocycle.IsFundamental.class_eq`. The formula
uses only surjectivity and has no assertion of uniqueness modulo norms.
It does not assert existence of a simultaneous cocycle.
