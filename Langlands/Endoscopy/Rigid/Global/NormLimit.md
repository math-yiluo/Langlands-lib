# Global reductive cocharacters as a direct limit

Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.8, pp. 57–58, defines the reductive
cocharacter group by a direct limit of norm kernels modulo augmentation.
`ReductivePlusTor` uses `reductiveCoefficients` for the pair of
fundamental groups and `globalNorm` for the limit over splitting levels.

At a finite level `Index.normImage` is the image of the kernel of
`Index.classNorm` in the absolute degree-zero quotient. The norm
transition formula and compatibility of direct images show these
subgroups increase under enlargement. Two splitting levels have a
common enlargement, so the union is a submodule. A general member has
an actual norm-zero representative at some splitting level.

`Tower.normTransition` restricts the divisor transitions to the kernels.
`Tower.Admissible.normEquiv` identifies their module direct limit with
the union. Two elements of the direct limit can be represented at one
stage, where injectivity of direct image follows from realization of
stabilizers. Surjectivity follows from cofinality and monotonicity of
the finite images. `Tower.Admissible.normEquiv_of` computes the
identification on every stage. The auxiliary relations in the absolute
model agree with augmentation at admissible stages by `Index.relations_eq`.

The common multiple for a reductive pair puts every finite kernel in
torsion. This gives the injection `reductiveToTor` into the full
absolute torsion subgroup. For torsion-free coefficients with torsion
quotient by the inner group, an admissible tower also gives the reverse
inclusion. Pass to a splitting tail, descend the torsion class to a
finite level by `Tower.Admissible.exists_toAbsolute_torsion`, and apply
`Index.torsion_le_ker_classNorm`. `torus_globalNorm_eq` specializes this
argument to the torus coefficients of §3.7.
