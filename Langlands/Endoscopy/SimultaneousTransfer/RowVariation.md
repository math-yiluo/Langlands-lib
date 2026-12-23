# Character rows from changes of the relative transfer factor

Consider a local family over a characteristic zero nonarchimedean local field
and a strongly regular source point $p$. This is a sufficient criterion for
the [character rows](CharacterRows.md) used for the inversion of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.9,
pp. 91–92, (4)–(5). It separates the finite Fourier calculation from the
geometric problem of finding endoscopic data that change the pairing.
The relative terms follow I.2.1–2, pp. 28–33, with the conventions of
[Bifactor](Bifactor.md).

## Individual shifts

A `RowAt` $p$ is a strongly regular row with $p$ in its matching locus. All
such rows have the same locus by `NormData.locus_eq_geometric`. For such a
row $r$ and a source point $q$ in the locus, form the two matching pairs
with source points $q,p$ in that order, keeping the auxiliary point fixed.
Write $R_r(q,p)$ for the quotient of the root products and $C_r(q,p)$ for
the **inverse** pairing of the geometric and dual cycles. Thus
$$
 \Delta_r(q)\Delta_r(p)^{-1}=R_r(q,p)C_r(q,p).
$$
`RowAt.Shift` from $b$ to $r$ with value $v$ at $q$ means
$R_r(q,p)=R_b(q,p)$ and $C_r(q,p)=v C_b(q,p)$. These shifts compose by
multiplication. Dividing the identities at two source points gives the
relative factor formula with multiplier $v_k/v_i$. Only the value at $p$
needs to be cancelled, and that value is a unit.

Let $Z$ denote the full centralizer of $p$. `FullVariation` asks for an
initial row $b$ through $p$ and, for each character $\psi$ of $H^1(F,Z)$,
a row $r$ through $p$ with shift $\psi(a)$ at every $q$ representing $a$.
The class uses the cocycle $x\sigma(x)^{-1}$ of
[RowCohomology](RowCohomology.md). If the pointed fiber of $H^1(F,Z)$
over the neutral class of $H^1(F,G)$ is a singleton, any row through $p$
suffices, since every occurring class is neutral. When $Z$ is a torus,
`TateVariation.full` deduces the condition from the corresponding condition
for each fixed dual point, using the normalized local Tate pairing in
`HasTorusValue` and surjectivity of torus duality.

## Obtaining the character table

`FullVariation.characters` applies [maximal torus containment](CentralizerTorus.md)
to use the [finite abelian subgroup](RowKernel.md) $S$ of $H^1(F,Z)$ that
indexes the rational classes. The proof transports its additive version to
the universe of the family indices using finiteness. For each additive
character $\chi$ of this copy of $S$, extend the corresponding unit-valued
character to $H^1(F,Z)$ and choose a row $r_\chi$ implementing that shift.
The column equivalence uses the actual representatives of $r_0$. Comparing
$r_\chi$ to $b$ gives the multiplier $\chi(a_k-a_i)$, and comparing $r_0$
to $b$ gives the multiplier one. This yields exactly the relative law for
`CharacterRows`, even when $r_0$ differs from $b$. No absolute normalization
of different rows is needed. The existence of shifts for a given family
remains a hypothesis.
