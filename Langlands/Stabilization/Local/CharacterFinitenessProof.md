# A common quotient for character ratios

`CharacterFiniteness.finiteness` proves `CharacterFiniteness.Statement`.
This supplies the arithmetic implication at the end of X.7.5, pp. 1235–1236
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2. The proof follows the elementary argument below; it does not use
the identification of idèle class characters with characters of the Weil
group.

## Openness and finite index

`level_open_finiteIndex` proves the first clause. For $n>0$, pull
$L(V,n)$ back from the idèle classes $C_E$ to the idèles. The preimage
contains every $n$th power and the positive unit idèles $U_+^V$ outside
$V$. Since $V$ is finite, it is open by
`isOpen_of_pow_mem_of_positiveUnitIdelesOutside_le`. The map from the
idèles to the class group is a quotient map, hence $L(V,n)$ is open.
The theorem `ClassFieldTheory.Global.Artin.openSubgroup_finiteIndex`,
that every open subgroup of $C_E$ has finite index, gives finite index.

## The kernel of a ratio

For each $\chi$ in the family, the private definition `ratio` restricts
the codomain of the continuous ratio $\chi/\psi$ to $A$. With the
subspace topology, $A$ is discrete since it is finite in a Hausdorff
space. Set $n=|A|$, so that $a^n=1$ for every $a\in A$. The ratio
therefore kills all $n$th powers. Its pullback to the idèles is trivial
on each local unit group away from $V$, by agreement of the two
characters there. The lemma `positiveUnitIdelesOutside_le_ker` therefore
gives triviality on the whole subgroup $U_+^V$, including the positive
archimedean factors. This proves the kernel assertion on both generators
of $L(V,n)$ (`ratio_ker`).

## Finiteness of the family

`family_finite` descends each ratio to $C_E/L(V,|A|)$. The map sending
$\chi$ to this function with values in $A$ is injective, by evaluation
on classes and cancellation of the common denominator $\psi$. The
quotient is finite by the first clause and $A$ is finite, so the set of
such functions, and hence the family, is finite.
