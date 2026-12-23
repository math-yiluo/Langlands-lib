# Vanishing from regular tests and local induction

`AuxiliaryDescentStatement` combines the sum identities in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VI.6.6–10. The three conclusions follow the order VI.6.8, VI.6.7,
VI.6.6. The formulation is conditional on the geometric comparisons
described below.

Fix a number field, a `LeviSeries` $s$ over a topological space with group
structure, a finite type of lifts `s.Fixed`, and a finite type $V$ of
places with decidable equality. Assume `barredCentreOrder s.E` is nonzero.
All weights use the same endoscopic Levi datum `s.E`.

## Regular orbital terms

For the regular auxiliary expression $J$ on pp. 714 and 719–720,
`RegularExpansion` gives a parameter set $P$ and, for each $y\in P$,
the data `p y` of `RegularInduction`. These include the local induction
formulas and the identification of compatible upper families and their
splitting factors in VI.6.10 (1)–(4). The split components use a common
finite-dimensional real inner product space. The expression `value` is
the sum over $P$ of the initial contributions in (1).

For each intermediate family $l\in\prod_v I_v$ the grouped summand has
finite support in $P$. There is a component diagram and a centre association
with parameter group $B_l$ in bijection with $P$, finite translation image
and finite product of local parameter groups. The bijection can depend
on $l$. We use its pullback of both the coefficient data and the individual
local orbital values.

`Transfers l` assumes the comparisons of `RegularVanishingStatement`
at each included parameter where the real map is invertible and the
orbital product is nonzero. These include projection to the diagram,
nonzero component indices, roots in the local connected groups, comparison
of the coefficient data under every translation, and the character
calculation for a distribution orbit. A linear functional on a subspace
containing the transported distributions must give the translated products
of local orbital values there. The first conclusion is `value = 0` if
`Transfers l` holds for every $l$.

## From regular tests to the inner sum

For an `ArchimedeanExpansion` $a$, fix a family $r$, a coset $t$ modulo
the common centre for $r$, and a translation index $n$. The predicate
`RegularTests` encodes the test function argument of VI.6.9 (3), p. 716.
There are vectors $\phi_{x,L}$ in a complex module and a form $\delta$
giving the translated terms for $x$ of label $t$. Vanishing of all forms
in a specified set of regular tests on any vector implies vanishing of
$\delta$ there.

For each regular form $\nu$, a regular expansion satisfying `Transfers`
must realize the values $b_{x,L}=\nu(\phi_{x,L})$. The predicate `Realizes`
embeds the lifts of label $t$ into $P$, preserving the ambient datum and
missing only zero initial contributions. At a matched parameter it embeds
the upper families into the splitting indices $L$ of $a$, preserving
the splitting factors and identifying $b_{x,L}$ with the product of
induced local values. A missed index must have zero **weighted** value
$e_{x,L}b_{x,L}$.

The second conclusion is the vanishing of the auxiliary sum at $(r,t,n)$
for the translated terms. Finally, if `RegularTests` holds eventually in
$n$ for every $r$ and each represented coset, the approximants are
eventually zero and `a.value` is zero. This is the inner sum of VI.6.6 (2)
in the splitting and limit model of `ArchimedeanExpansion`, pp. 716–719.
The construction of geometric test vectors, detection by nearby regular
orbits, and the local approximation and transfer formulas are inputs.
