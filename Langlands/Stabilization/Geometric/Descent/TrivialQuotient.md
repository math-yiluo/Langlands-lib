# The rank-zero central datum

For the central data of Arthur, *A stable trace formula I*, §1 and
*A stable trace formula II*, §§1–2, take the split torus $Z$ indexed by
the empty type. This specializes geometric descent to the case with
no central translations. The construction here concerns a single
connected reductive group $G$ over a field $F$.

For every test scheme $T$ the group $Z(T)$ is a product indexed by the
empty type, hence has a single element. The torus is induced because
it is split. Its closed inclusion into $G$ factors through the unit
subgroup and has that subgroup as its image. Pointwise the unit belongs
to the center. Thus `quotient` identifies the identity of $G$ as the
fppf quotient by this central inclusion, using the quotient theorem
for the unit subgroup.

Both rational translation stabilizers, for conjugacy over $F$ and for
conjugacy after an extension $L/F$, are subgroups of $Z(F)$. Each has
order one by `stabilizers`. The assertion holds for every rational
section of $G$.

Over a number field, `character` is the constant continuous homomorphism
$Z(\mathbb A_F)\to\mathbb C^\times$ with value $1$. It is unitary and
trivial on principal points. Uniqueness follows by evaluating any
homomorphism at the identity, the only adelic point. At each place the
identity induces the identity on local points, so `levels` shows that
every family of level subgroups is unchanged by this quotient.
