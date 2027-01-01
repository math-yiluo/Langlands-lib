# Fixed fields and the norm in a signed reduction

`ReductionNormsStatement` formalizes the field calculations of T. Kaletha,
*On L-embeddings and double covers of tori over local fields*, Amer. J.
Math. **148** (2026), §2 p. 1235, §5.3 Corollary 5.3.3(1)–(3), Corollary
5.3.4 and Definition 5.3.5, pp. 1264–1265, and the norm products in
Construction 5.4.3, p. 1266 (`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

Take a common finite Galois extension $K/F$ in any characteristic.
`TransversalNormStatement`, the first clause, identifies a product over
left coset representatives $U$ for $J/H$ with the algebraic norm on
units of the fixed field, for arbitrary subgroups $H\le J$ of $Γ=\mathrm{Gal}(K/F)$.
Both sides are evaluated in $K^\times$. The formula

$$\prod_{s\in U}s(y)=N_{K^H/K^J}(y)$$

uses the bijection between cosets and embeddings of $K^H$ over $K^J$ into
an algebraic closure. Every embedding extends to $K$, which is normal
over $K^J$, and agreement on $K^H$ is precisely equality of cosets.
This gives the explicit field interpretation of the orbit products even
for a nonnormal subgroup $H$ of $J$.

For a reduction $π$ of the index sets of two cover data put $b=πa$,
$H=Γ_a$, $J=Γ_b$, $P=Γ_{±a}$, $Q=Γ_{±b}$. `π.norm a` is the product of
the maps on units for `π.normReps a`. The assertion gives its independence
of the transversal on `D.fieldUnits a` and membership in `E.fieldUnits b`.
It is unchanged on replacing $a$ by $-a$, commutes with Galois transport,
is the identity for the identity reduction and composes in the order of
the reductions. The last two laws follow from the trivial and tower norms.
`π.inflate χ` evaluates $χ_b$ on this product, for either χ-data or ζ-data.
The definition uses an ambient function on $K^\times$ as in `IsCharacterFamily`.
Only its restriction to the indicated field units has the norm interpretation.

For symmetric $a$, the fixed fields satisfy

$$F_a=F_{±a}F_b,\qquad F_{±b}=F_{±a}\cap F_b.$$

`IsPairRestriction` requires a multiplicative equivalence of the actual
Galois groups over the pair fields taking each automorphism to its restriction.
The equation compares values on all elements of the two fields equal in $K$.
The inclusion $F_b\subseteq F_a$ follows from $H\le J$ in `ReductionOrbitsStatement`.
On `D.pairUnits a`, `π.norm a` takes values in `E.pairUnits b` and may be
computed with any transversal for $Q/P$. Indeed a transversal for $J/H$
works for both. Thus the first clause identifies the restriction as the
norm $N_{F_{±a}/F_{±b}}$. The comparison of quadratic characters also needs
local reciprocity and is separate. The calculation needs only the signed
actions of the data, without a condition on the torus labels.
