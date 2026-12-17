# Transport between trivializations of fppf torsors

Let $U\to S$ be a single fppf cover. Suppose two torsors $P,Q$ under the
same group scheme have sections $x,y$ over $U$ with the same difference
cocycle. The convention is $\xi(a,b)\cdot b^*x=a^*x$ for lifts $a,b$ to
$U$, and likewise for $y$. `transport` constructs a natural map from $P$
to $Q$ carrying $g\cdot a^*x$ to $g\cdot a^*y$.

For $z\in P(T)$ and a test $t:V\to T$ with lift $a:V\to U$, let $g_a$
be the unique element taking $a^*x$ to $t^*z$. Then
$g_b=g_a\xi(a,b)$. This implies that $g_a\cdot a^*y$ is independent of
$a$. Naturality of the action and the difference map permits descent via
`descend` from `Families`. Separation gives naturality of the descended
map, and evaluation at the identity test gives the stated formula.

`arrow_of_sections` applies the construction in both directions. The two
composites are identities locally by the formula, and the same local
calculation proves equivariance. If $x,y$ have the same image in the
scheme being acted upon, the maps to that scheme agree after transport
by equivariance. This produces an arrow of quotient objects. `hom_ext`
shows that the image of $x$ determines such an arrow, since every section
is locally a translate of a restriction of $x$.

For comparing sections after extending a field, `section_injective` needs
only an epimorphism of tests. If two sections become equal, their
difference becomes the identity in the represented group. Cancelling the
epimorphism shows that it was already the identity, so the sections agree.
