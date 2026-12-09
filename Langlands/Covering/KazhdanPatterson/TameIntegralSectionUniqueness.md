# Uniqueness of tame integral special-linear splittings

Let a central extension of the special linear group over a valued field have
kernel killed by a positive integer invertible in the valuation ring. Any two
group homomorphisms splitting its projection on the integral special linear
subgroup are equal.

An integral transvection is the indicated power of an integral transvection in
the same root subgroup, by dividing its parameter by the exponent. The two
lifts of this root element have equal powers because their ratio is in the
central kernel. The subgroup on which the splittings agree therefore contains
all integral transvections. Over the valuation ring, elementary reduction
writes an integral matrix as a product of an elementary matrix and a unit
diagonal. For determinant one, the diagonal is a product of simple coroot
matrices. Each coroot matrix is a product of root transvections with integral
parameters, so agreement extends to the whole subgroup.

This gives uniqueness for the special-linear splitting used in the tame
integral level of Proposition 0.1.3, p. 44. The proof uses
`exists_mem_elementarySubgroup_mul_diagUnit`, `simpleCorootCoordinates` and
`pow_eq_of_map_eq_of_central_kernel`. [Kazhdan and Patterson, *Metaplectic forms*](https://www.numdam.org/item/PMIHES_1984__59__35_0/).
