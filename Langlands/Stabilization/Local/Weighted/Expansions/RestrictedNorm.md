# Restriction of scalars in the norm equations

This is the coefficient-algebra calculation of MW, volume I, III.2.2,
pp. 322–324, for the passage from the splitting field back to the ground
field. Write $k$ for MW's ground field and $K$ for the p-adic field called
`F` in Lean, corresponding to MW's $E$. Assume $k$ has characteristic zero
and $K/k$ is finite. Put $\Omega=\overline K$.

Take a finite set $I$, a positive integer $N$ and a subgroup
$V\subset(K^\times)^I$ containing the $N$th powers. Use the tensor norm
pullback `NormRows.Points` and the same monomials as in `NormCoordinates`.
Restriction of scalars evaluates the equations over $K\otimes_k R$ at
a $k$-algebra $R$. The base homomorphism at this algebra is a map
$i:T\to((K\otimes_k R)^\times)^I$ from a commutative group.

`RestrictedNormStatement` constructs a nonempty finite family of blocks,
finite abelian extensions $E_{jm}/K$ for their rows, a distinguished block
$j_0$ and a $K$-algebra map $a:\Omega\to K\otimes_k\Omega$. It gives the
following properties of this single family.

* At $R=k$, an element $t$ lifts exactly when the vector $i(t)$ belongs
  to $V$ under `evaluate`, the identification $K\otimes_k k\simeq K$.
* For every $\Omega$-algebra $R$ with compatible $k$-algebra structure,
  `extend` uses $a$ to give $K\otimes_k R$ a structure of $\Omega$-algebra
  extending its first-factor $K$-algebra structure. `restrictedChart` keeps
  the base and takes the free coordinates of `chart`, then applies
  `evaluateSplit` to each free unit. It is a bijection onto $T$ times the
  product of copies of $R^\times$ indexed by
  $\mathrm{Index}(E,j_0)\times\operatorname{Hom}_k(K,\Omega)$.
  This set is finite and the corresponding Laurent group scheme over
  $\Omega$ is connected.

The theorem describes the restricted equations on rational and geometric
coefficient algebras. It allows an arbitrary base homomorphism at each
algebra. It does not assert representability of such arbitrary input data.
