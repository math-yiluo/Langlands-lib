# Matching restricted orbit tuples by the ordinary index

An `IndexedOrbits` list consists of local orbits with a compatible automorphism $F_v$ of the commutative centralizer $J_v$, a value $n_v(c)$ in an additive group $Y_v$ for each index, and a comparison

$$
 e_v:J_v/(1-F_v)J_v\simeq Y_v,\qquad e_v([z_c])=-n_v(c)
$$

for the twist $z_c$. This is the sign convention of the completed inverse transporters. The comparison in the structure uses multiplicative notation for $Y_v$.

The construction `family` uses the integral choices of `IntegralOrbitChoice`. The stabilizers agree with those of the original list. Writing the boundary as $a/F_v(a)$ gives the additive comparison `localIndex`. The change of representatives multiplies each twist by a boundary, so `component_value` gives the same negative index after normalization. The product Frobenius restricts to the adelic centralizer because the local embeddings intertwine Frobenius and the ambient integral groups are stable.

## Matching formula

Take a `FrobeniusCentralizer` on the restricted product $J$ with this coordinate action. Suppose Lang's equation is solvable on the centralizer model at almost all places. Each restricted tuple $c$ has an adelic parameter $z(c)$, so its local twist classes vanish almost everywhere by `LocalAction.almost_zero`. The formula for these classes shows that the ordinary indices also have finite support.

Let $f_v:Y_v\to B$ be additive homomorphisms and let $H$ be the sum of $f_v e_v$ on the direct sum of local coinvariants. Write $p$ for projection from $J$ to this sum and $P$ for the principal subgroup. **Assume** $p(P)=\ker H$. Then `matching` gives, for any finite set $D$ containing the support of the indices and any $j\in J$,

$$
 z(c)/(F(j)^{-1})\in P\,(1-F)J
 \quad\Longleftrightarrow\quad
 \sum_{v\in D} f_v(n_v(c_v)) = H(p(j)).
$$

Indeed, injectivity of each comparison turns the support condition into the one required by `match_inverse_frob` from `RestrictedCoinvariants`. That result gives a sum of the twist classes equal to $-H(p(j))$. Substituting the negative ordinary indices and cancelling negation proves the formula. The global image condition is an input to this argument.
