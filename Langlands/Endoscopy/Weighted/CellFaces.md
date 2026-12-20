# Levi rows over a common orbit

In J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§4.4, pp. 146–147, each face contributes a weight evaluated on the
Levi component of an Iwasawa decomposition. This module combines
`RationalLie.CellRow` with `LieDescentRow.Faces` to carry out the
passage from those evaluations to a single weight on the quotient of
the covering group. The construction is conditional on `CellFaceStatement`
and the geometric and measure data specified below.

## The family

For an integral model $M$ over the integers of a nonarchimedean local
field, `CellFamily` gives an integral cocharacter $\chi_L$ at each index
$L$. Its row `B L` lives on the centralizer of the generic cocharacter.
`CellFamily.W` equips the Lie sum on that Levi with the prescribed
measures, class factors and scalar $d_L$. The class factors enter the
transfer sum separately. Only $d_L$ enters the sum of weights here.

The comparison takes place in characteristic zero, with continuous
adjoint action, a closed orbit of $z$ and a locally finite measure
$\nu$ on its stabilizer quotient. At each selected class $c_L$ the
image of its Lie point must be $z$. `measureAt` transports the same
$\nu$ across this equality. Each `CellRow.Comparison` includes the
reductivity, regularity, centralizer and Haar comparisons at that point.

## Passage to the sum

`CellRow.faceAt` eliminates the point equality. It uses
`CellFaceStatement` for the parabolic integration data,
`CellRow.integrable` for the integrand on the common quotient and
`CellRow.vertices_factor` to evaluate the extended vertices in any
Iwasawa decomposition. `CellFamily.faces` chooses these extensions
independently and adds the evaluation identities for a finite family.
For $g=i_L(l_L)t_La_L$ at each $L$, the result is

$$
  S.\mathrm{weight}([g]) =
  \sum_L d_L\,\mathrm{vol}_L\bigl(\mathrm{conv}(Y_L([l_L]))\bigr),
$$

where $t_L$ belongs to the unipotent radical and $a_L$ is integral.
`LieDescentRow.Faces.integral` therefore applies with the common test
on the Lie lattice of $M$.

`CellFamily.coverFaces` assumes a group map $\pi$ out of the covering
group. It requires compatible Levi maps, inclusion of the images of
the radicals and the integral subgroup in the corresponding subgroups
downstairs, the individual volume identifications, and a weight formula
downstairs for arbitrary simultaneous factorizations. It uses
`cellDecomposition` at every index, maps the factorizations by $\pi$,
and substitutes into that formula. This identifies the quotient weight
with $w(\pi g)$ at every representative. Identifying the specific
cocharacters and verifying the weight formula for the centralizer
remain separate geometric inputs.
