# Fixed integral level on restricted products

For a `LangSubgroup` with endomorphism $F$ and integral subgroup $L$, write
$K=L^F$. On $G/K$ define the defect
$$
 d(gK)=g F(g)^{-1}.
$$
This is well defined because right multiplication by $k\in K$ multiplies
both terms of the quotient on the right by $k$. Left translation gives
$d(hx)=h d(x) F(h)^{-1}$. For an equivariant centralizer embedding $e$ the
exact coset condition `Fix` with parameter $a$ is precisely $e(a)=d(x)$.
Thus `Matches` asks for such an $a$ in the class of the prescribed twist
modulo principal elements and Frobenius boundaries.

Consider a family of these groups with the cofinite restriction defined by
the $L_i$. `cosetEquiv` identifies the adelic quotient by the fixed integral
level with the tuples $x_i\in G_i/K_i$ having integral representatives at
all but finitely many indices. This is a restriction on the cosets since
$K_i\le L_i$. The local cosets determine the global coset because the level
is the full product of the $K_i$. Conversely the chosen representatives of
such a tuple form an adele and give its inverse image. In particular the
restriction uses $L_i$ for the representatives even though the quotient
uses $K_i$. `localize_smul` and `restricted_defect` show that localization
respects translation and computes the defect componentwise. These are
direct consequences of the group laws and fixed levels in
`RestrictedFrobenius`.
