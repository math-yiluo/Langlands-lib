# Transport of the realized defect

`Epsilon.heightChange` proves `Epsilon.HeightChangeStatement` for an
additive isomorphism $e$ of the height group of a Levi chart $M$ onto
another group. The construction in `exists_change` uses the identity
on functions. The transport of `Epsilon.Realizes` works for **every**
`HeightChange M e`.

First compare the two cuts at $a$ and $e(a)$.
Additivity combines the transformed origin and linear height. Injectivity
identifies the two tests for equality of heights. Surjectivity then
gives equality of the almost compact submodules, since the level condition
is unchanged.

The identity on functions preserves corresponding slices. Hence it
preserves the orbital evaluations on representatives and sends the
orbital kernel into the new kernel. The induced map of quotients is
injective by `QuotientStatement`, applied to all the orbital indices
of the original chart. It is surjective by lifting a representative.
Checking on representatives also shows that the map commutes with
including a compact test and carries the component at $a$ to the
component at $e(a)$ in the unchanged compact quotient.

For any `HeightChange`, regular evaluation transports the first two
clauses of `Realizes`. For uniqueness, lift a competing class by
surjectivity and use the original uniqueness on the prescribed locus
$V$. For geometric distributions, write $S$ for the map on classes
and pull back a compatible evaluation $R$ by
$R'(\delta)(x)=R(\delta)(Sx)$. For a distribution at $y$, compatibility
on the new chart uses the component at $e(P.\mathrm{height}(y))$.
The component identity gives compatibility on the old chart, so its
geometric formula applies. Linearity of $S$ and compatibility with
compact tests give the same compact correction to the transported
comparison map. Finally compose the linear
choice of representatives with the test equivalence, which leaves the
underlying function and its level unchanged.
