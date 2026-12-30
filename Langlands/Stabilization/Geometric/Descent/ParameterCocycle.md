# Torus points in the parameter fibre

This is the common dual torus calculation in Arthur, *A stable trace formula II. Global descent formulas*, §3, Proposition 3.1(i)–(ii), especially pp. 37–40. The inputs are the smooth Galois modules $A,B,T$, equivariant maps $A\xrightarrow f B\xrightarrow j T$, and `WeylData` for the inclusion $j$. The intended modules are the two dual centres and the common dual torus. The parameter $s$ is fixed modulo $j(B)$.

## Sign of the cocycle

`cocycle` takes values in $B$. Its value at $g$ is the unique preimage of $s-gs$ under $j$. The inverse on the image preserves local constancy by composition. Applying the injective map $j$ reduces the crossed homomorphism identity to cancellation of $gs$. Thus translation by $j(b)$ replaces the cocycle $a$ by $a-\partial b$ in the convention $\partial b(g)=gb-b$.

## The image and the equivalence relation

`AmbientCondition` on $t$ asks for a cocycle $z$ of $A$ with locally trivial class and $t-gt=jf(z(g))$ for every $g$. `ambient_iff` identifies this on $s+j(b)$ with membership of the class of $b$ in `lifts f a`. Both directions follow by testing equality of cocycles pointwise after $j$.

`classOf` projects these torus points to `Fibre`. To prove surjectivity, lift through both quotients and take $s+j(b)$. By `project_eq_iff`, the two points $t,u$ have the same class exactly when $w t=u+jf(c)$ for some representative $w$ of a Galois-fixed coset in the normalizer and some $c\in A$. Surjectivity and the cohomology criterion `nonempty_iff` give `points_nonempty`. Any such point forces the class of $a$ itself to be locally trivial by functoriality. The identification here is in fixed torus coordinates. Geometric identification of isomorphisms of pairs requires the normalizer comparison.
