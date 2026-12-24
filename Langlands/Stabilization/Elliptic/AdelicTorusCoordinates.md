# Evaluating cocharacters over a semilinear map

Let $E/F$ be a field extension and $T$ a commutative group scheme over $F$.
When $T_E$ is split, `evalEquiv` identifies $T(A)$ with
$A^\times\otimes X_*(T_E)$ for every commutative $E$-algebra $A$ equipped
with the compatible $F$-structure. The tensor product uses the lifted integers.
The construction applies `TorusPointsTensor.tensorPointEquiv` on $\operatorname{Spec} A$,
using the unit coordinate on $\mathbb G_m$ and the affine base change comparison
on $T$. Thus `evalEquiv_tmul` is `WeilGm.cocharacterValue` and the tensor law
gives `cocharacterValue_add`.

For an $F$-algebra map $f\colon A\to B$ acting by $\sigma\in\operatorname{Gal}(E/F)$
on the structural maps, `cocharacterValue_semilinear` shows that applying $f$
to the point $\nu(u)$ gives $(\sigma\nu)(f(u))$. This formula requires no
splitting assumption. On spectra, the square relating $f$ to $\sigma$ makes
$\operatorname{Spec} f$ a map over $E$ after changing the source structure by
$\operatorname{Spec}\sigma$. The unit on that test scheme is unchanged by
reinterpretation and pulls back to $f(u)$. The result follows by projecting
`transportCocharacter_points_left` to the original group scheme.

`cocharacterValue_semilinear_of_eq` gives the same formula with a separate
cocharacter $\nu'$ and a hypothesis identifying it with $\sigma\nu$.
Its proof composes that equality with the lattice transport formula before
applying semilinearity for group homomorphisms.
