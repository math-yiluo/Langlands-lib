# Primitive generators of the cup algebra of a proper connected group

Let $K$ be separably closed of prime characteristic different from the prime
$\ell$, and put $F=\overline{\mathbf Q}_\ell$. Let $G$ be a proper connected
$K$-group scheme of dimension at most $d$. Suppose $L\in H^2(G,F)$ satisfies
$L^d\ne 0$. Use an $F$-algebra structure on the total cup ring whose scalar
map is pullback of scalars from the base point.

In `GroupCupExteriorStatement`, $p,q\colon Z\to G$ are the projections in any
presentation of the product over the point with $Z$ separated of finite type.
Their product `p * q` in the group of $Z$-points is the multiplication map
$m\colon Z\to G$. Write $a(v)$ for the ordinary cup class corresponding to
$v\in H^1_c(G,F)$ by properness. The conclusions are

* $m^*a(v)=p^*a(v)+q^*a(v)$ for every $v$,
* $\dim_F H^1_c(G,F)=2d$, and
* there is an $F$-algebra isomorphism $\bigwedge_F H^1_c(G,F)\simeq H^*(G,F)$
  sending each generator $v$ to $a(v)$.

This is a cohomological input to the point case of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §7.4.3 (p. 118) and Proposition 7.5.1 (p. 122).
The top-power hypothesis separates the use of a Lefschetz class from the
algebra calculation. The conclusion concerns cup multiplication and pullback
by the group law. Passage to the homological Tate module and freeness for a
scheme acted on by the group require further arguments.
