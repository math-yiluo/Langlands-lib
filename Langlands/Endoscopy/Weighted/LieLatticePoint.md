# The Lie lattice as an extension condition

Let $R$ be a domain with fraction field $F$ and $M$ an integral model of an
affine group scheme $G$ over $F$. For $x\in\operatorname{Lie}(G)(F)$,
`liePoint M x` is the corresponding $F$-point of the vector scheme of the
integral group. It uses the inverse of `genericLieEquiv` followed by the
representation of the dual-number kernel by `Lie.vectorPoints`.
`groupPoint` takes a rational group point through the inverse generic
isomorphism and the base change equivalence. Its underlying map is the
original point followed by `intoModel`.

`liePoint_smul` identifies the Lie point of an adjoint translate with the
action on the vector scheme by `groupPoint`. The affine action formula reduces
this to compatibility of the differential of the inverse generic isomorphism
and of the kernel base change equivalence with conjugation.

By `liePoint_extends` the underlying map of the Lie point extends from
$\operatorname{Spec} F$ to $\operatorname{Spec} R$ exactly when the vector
belongs to the model's Lie lattice. Indeed `extends_iff` converts an extension
to an $R$-point with the specified change of coefficients. Write that point
as `vectorPoints` of an integral tangent vector. Naturality in $R\to F$
then identifies the restriction equation with the equality defining the
image of the integral Lie module, in both directions. `lattice_iff_extends`
specializes this to the valuation ring of a valued field and the set
`RationalLie.lattice`.
