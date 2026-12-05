# Constant-coefficient cohomology over sheeted opens

Let `X` be a topological space, `R` a commutative ring, and `M` an `R`-module.
Fix an injective resolution `I` of `LocallyConstantFunctions.sheaf X R M`.
Here `H I n U` computes the degree-`n` cohomology on the open `U` by evaluating
that resolution at `U`, as in `OpenMayerVietoris`. The predicate `Good I U`
requires vanishing in degrees at least two and finiteness in degrees zero and
one. The results below are derived from the open-set Mayer–Vietoris sequence and
the covering-space and contractible-space results in `PlaneCoveringSheets` and
`OpenMayerVietoris`.

## Sections and gluing

`finite_H0_iff` uses the degree-zero comparison with locally constant functions.
If two open subsets of `U` together miss only points of a finite set `D`,
`finite_lc_of_cover` embeds the locally constant functions on `U` into the
product of the two spaces of locally constant functions and `D → M`. For this
embedding, values at points of `D` outside `U` are set to zero. The product is
finite when its three factors are finite.

`eq_zero_of_le_sup` uses Mayer–Vietoris for a positive-degree class on `U = A ⊔ B`
whose restrictions to `A` and `B` are zero. Surjectivity of restriction from
`A` to `A ⊓ B` in the preceding degree expresses every class on the intersection
as a difference of restrictions, so the original class is zero. In
`good_of_le_sup`, vanishing in positive degrees on `A ⊓ B` provides this
surjectivity for the vanishing claim in degrees at least two. The
Mayer–Vietoris sequence gives finiteness in degree one from the finite degree-zero
group on `A ⊓ B` and the finite degree-one groups on `A` and `B`. The preceding
argument for sections gives finiteness in degree zero.

## Sheet decomposition and restriction

Let `Ψ : C(X, ℂ)` and let `U` be the preimage of a sheeted open `S`, meaning that
`IsSheeted Ψ S` holds. Over a nonempty `S` the sheets are indexed by the fibre
over a chosen point `a₀ : S`. When `X` is Hausdorff and the fibres are finite,
`sheeted_eq_zero` applies vanishing on contractible opens to each of the finitely
many disjoint open sheets. The empty case uses vanishing on the empty open.

For preconnected `T ⊆ S` containing `a₀`, `sheeted_lc_eq` compares a locally
constant function on the preimage of `T` at a point of a sheet with its value at
the indexing point over `a₀`. This comparison uses the continuous section over
`T` given by that sheet. Taking `T = S` makes evaluation on the fibre injective,
which proves `sheeted_finite_H0` for finite fibres and finite `M`. The function
space on the empty open is a singleton. Together the degree-zero and vanishing
results give `sheeted_good` under the Hausdorff and finiteness hypotheses.

For a sheeted `S' ⊆ S`, `sheeted_res_surjective` assumes `X` is Hausdorff and the
fibres are finite. In degree zero it extends a locally constant function on the
preimage of `S'` by choosing the indexing fibre over a point in `S'` and copying
the value at each fibre point onto its entire sheet over `S`. The sheets are
open, and `sheeted_lc_eq` checks the extension on `S'`. The empty `S'` and all
positive degrees have zero target cohomology. Finally,
`eq_zero_of_sheeted_left` applies `eq_zero_of_le_sup` when the left open and its
intersection with the right open are preimages of nested sheeted opens. In
positive degrees a class that restricts to zero on the right open is then zero.
