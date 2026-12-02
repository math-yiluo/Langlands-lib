# Local images of open subgroups of finite adelic similitudes

`AlgebraInvolution.FiniteAdelicLocalImageStatement` says that for a finite
rational algebra with involution, an open subgroup `K` of its finite adelic
similitude group and a point `g` of that group, the component of `g` lies in the
image of `K` at all but finitely many places of `ℚ`.

This is the restricted-product support observation behind the local unit
condition for a finite sum of Hecke double cosets. If the level factors as
`K^p K_p`, a representative with component in `K_p` contributes the local
unit at `p`. The local image assertion itself only uses openness. The Hecke
unit condition is in R. Kottwitz, *On the λ-adic representations associated to
some simple Shimura varieties*, Invent. Math. 108 (1992), §1, condition (c),
p. 656.

`AlgebraInvolution.eventually_finiteLocalMap_mem_map` proves the assertion.
The idempotent supported at one place tends to zero as that place ranges over
the cofinite filter. The idempotents belong to the product of the local
valuation subrings, where convergence follows coordinate by coordinate. For a
pair of finite adeles, the algebra homomorphism selecting the first adele at
that place and the second elsewhere therefore tends pointwise to the second
projection. Tensor product induction transports this convergence to the scalar
extensions of the algebra. The units topology tracks both a value and its
inverse, so the resulting maps on similitude points converge at each fixed
point of the group over the product algebra.

Applying this construction to the pair `(g, 1)` gives a finite adelic point
with the prescribed component at the selected place. The points converge to
`1`, so they eventually belong to `K`. Each such point witnesses membership of
the prescribed local component in the image of `K`.
