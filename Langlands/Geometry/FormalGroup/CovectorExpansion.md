# Expansion along a field basis

Let \(K/k\) be an extension of perfect fields of characteristic \(p\),
\(b\) a basis of \(K/k\), and \(A\) a commutative \(k\)-algebra of
characteristic \(p\). Assume the tensor algebra \(K\otimes_k A\) is
nontrivial of characteristic \(p\). `Expansion.Represents` expresses
\[
 y=\sum_i [b_i]\, CW(1\otimes -)(x_i)
\]
by eventual equality in each coordinate of the finite partial sums. The
family \(x\) must have a common tail bound and finite support at each
coordinate. This relation respects addition, negation, and maps of
algebras, since the base extension of such a map is \(K\)-linear.
A finitely supported family gives the ordinary finite sum.

`exists_represents` proves existence when \(A\) is Noetherian. The
nilradical of \(A\) is then nilpotent. By `coord_nilpotent` each
sufficiently late entry of \(y\) has all its tensor coordinates in that
ideal. Hence \(y\) has a tail bound extended from \(A\).

Induct on the number of steps needed to exhaust the bound. At each entry
\(-j\) take the ordinary tensor coordinates of \(y\) in the basis
\(b_i^{p^{-j}}\). They give a sparse family of full covectors satisfying
the given bound, because coordinates preserve membership in extended
ideals. Sum their basis terms to obtain \(z\). On the layer exposed by
the next step, `sum_mod_step` and `smul_mod_step` turn the sum into an
ordinary tensor expansion in precisely the chosen basis. Thus \(y-z\)
satisfies the next bound. Add its expansion to the one for \(z\). At
an exhausted bound the covector is zero.

`Represents.zero` uses the same layer computation in reverse. For each
index take a sufficiently large partial sum containing it. If the limit
is zero, the tensor sum on the layer belongs to the extended next ideal.
Extracting the given coordinate shows that the corresponding component
satisfies the next bound. Iteration makes every component zero. Applying
this argument to differences also yields uniqueness.

This is an internal expansion argument for the covectors of Fontaine,
*Groupes p-divisibles sur les corps locaux*, Chapter II, §1.5,
Proposition 1.1, printed pp. 74–75. It requires no finiteness of the
field extension.
