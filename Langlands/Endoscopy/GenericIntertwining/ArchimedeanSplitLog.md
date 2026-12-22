# The split logarithm and Levi characters

AGIKMS §1.3 defines $H_M$ by pairing with rational characters of a
semistandard Levi. For a continuous character $\chi$ of the full Levi
`P.leviSubgroup`, `character_splitCoord` proves the comparison

$$
 |\chi(z)|_F = \exp\bigl(\operatorname{characterWeight}(\chi)
                 (\operatorname{splitCoord}_P z)\bigr).
$$

Here `localAbs` is the norm to the power $[F:\mathbb R]$, giving the real
absolute value and the square of the complex norm. `characterWeight` is
the real linear form $X\mapsto\log |\chi(\exp X)|_F$. The exponential of
the split part is multiplicative under addition, hence the logarithm is
additive. Continuity gives real linearity. The norm character is positive
and its square is one on `P.zeroLeviSubgroup` by the definition of that
subgroup. It therefore has value one there. Factoring off this zero Levi
part proves the comparison.

This applies in particular to each rational character given by a continuous
evaluation on the Levi. `splitCoord_eq_iff` gives uniqueness when the test
family consists of **all** continuous real characters. Indeed, equality
of absolute values means equality of squares. Dividing by the proposed
split exponential therefore gives an element of the zero Levi. This
uniqueness argument makes no assertion about whether a smaller family of
algebraic characters separates split directions.

`WeylLift.characterWeight_pull` identifies the weight of a pulled-back
character with the original weight composed with the split equivalence.
It uses the full Levi equivalence for a representative transporting split
parts and its compatibility with exponentiation from `ArchimedeanLifts`.
