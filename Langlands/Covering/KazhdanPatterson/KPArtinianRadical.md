# Testing the adjusted commutator on a finite algebra

Let $F$ be a field of characteristic zero, $n>0$, and $r>0$.
Assume `KPMezoAssumptionOne n r c`, that $n$ kills the values of the
commutator, and that the radical of the field pairing for each finite
extension consists only of $n$-th powers. This last condition is
`KPCommutatorData.FieldPowerCriterion`. Then `KPCommutatorData.general_root`
shows that if the adjusted commutator of $g\in\mathrm{GL}_r(F)$ with each
element of its centralizer is trivial, $g$ is an $n$-th power. The proof
extends the field-block argument for regular semisimple matrices to the
possibly nonreduced algebra $F[X]/(\chi_g)$. It uses the coprimality of
$n$ with every positive integer at most $r$.

## Repeated residue fields

For a representation $\rho$ of a reduced finite commutative $F$-algebra
$R$, `reduced_root` tests a unit $u$ of $R$ against all units of $R$ via
$\rho$. In `adjusted_residues`, a field $R/m$ may occur with multiplicity
$d$. For any unit $b$ in this field take a test unit reducing to $b$ there
and to $1$ at every other maximal ideal. The decomposition into fields
supplies such a unit. The resulting commutator is the $d$-th power of the
field pairing of $u\bmod m$ with $b$. For every field that occurs,
$1\le d\le r$. The pairing has order dividing both $n$ and $d$, hence is
trivial. The field hypothesis supplies an $n$-th root in each occurring
field. Taking $1$ in unused fields gives a unit whose represented $n$-th
power is $\rho(u)$.

## Nilpotents

For general $R$, `artinian_root` splits the quotient map to the reduced
algebra $S=R/\sqrt{0}$. Indeed, $S$ is a product of finite separable field
extensions and hence étale. Formal smoothness lifts the identity through
the nilpotent ideal $\sqrt{0}$. Write $\sigma$ for the section. The unit
$u/\sigma(\bar u)$ is $1$ in each residue field, so `exists_pow_of_maximal`
gives $u=w^n\sigma(\bar u)$. The first factor pairs trivially with all
represented units by multiplicativity on commuting pairs. Apply the reduced
case to $\rho\circ\sigma$ and multiply the resulting root by the image of
$w$. Finally use the characteristic polynomial algebra with its evaluation
homomorphism. All its represented units centralize $g$ and the tautological
unit represents $g$ itself.
