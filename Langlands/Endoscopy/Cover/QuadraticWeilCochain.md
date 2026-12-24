# Quadratic Weil cochain in the splitting field coordinates

Let $E=F(\sqrt d)$ be a quadratic extension of a characteristic-zero field.
The quotient of the crossed product `Relative d u` is written with signs.
`fieldProjection` composes this projection with `signIso` to take values in
$\operatorname{Aut}_F(E)$. The kernel has index two. The induced actions on
the two lattices and the dual torus are unchanged, so the root and root-pair
stabilizers are unchanged as well. Consequently, for $u$ outside the norm
subgroup and $\chi$ satisfying `IsChi`, the Weil-side character conditions
and transversal choices in `EndoscopicSL2.weil` hold for this projection.

`fieldCochain` implements the cochain of Langlands and Shelstad, *On the
definition of transfer factors*, §§2.4–2.6, with simple root $2$ and the base
of `SL2.ambientPairing`. There is one orbit representative $2$, the
root-pair transversal is $\{1\}$ and the two lifts are $1$ and `flipLift`.
The base gauge and the gauge of these choices agree on every integer, so
the correction product is empty. Replacing the stabilizers and actions by
the sign versions then reduces evaluation at the generating cocharacter to
`chiValue_eq`. It gives $\chi(x)^2$ for $w=xj^i$.

For a character with `IsChi`, this square is $\chi(x/\bar x)$ by
`IsChi.parameter`. Evaluation at the generator determines a point of the
dual torus by `SL2.j_injective`. Thus `fieldCochain_inv` identifies the
inverse of the entire cochain with `relativeParameter` of the inverse
restriction of $\chi$ to the norm-one torus.
