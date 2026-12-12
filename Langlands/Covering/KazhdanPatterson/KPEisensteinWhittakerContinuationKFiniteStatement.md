# Whittaker coefficients for sections finite under the archimedean compact subgroup

`KPEisensteinWhittakerContinuationKFiniteStatement` states the continuation and residue
assertions of Kazhdan and Patterson, *Metaplectic forms*, §II.2, Theorem II.2.3, pp. 120–121,
for a restricted space of sections. The restriction is additional to the smoothness and
finite level of §II.1, pp. 108–109. This module states the assertions without proving them.

## Sections and continuation

`KPEisensteinWhittakerContinuationKFiniteProperties` uses a restricted product cover `D`
with rational lift `σ`. The final statement specializes to the Hilbert symbol cover with
parameter `c` and its rational splitting, for every injective coefficient character `ε`.
The hypotheses on the number field, roots of unity, Steinberg and local topological data,
and compactness of the additive adelic quotient are those of
[`KPEisensteinWhittakerContinuationStatement`](KPEisensteinWhittakerContinuationStatement.md).

Fix an Eisenstein character `ω` of real exponent `l`. Write `S` for the set of members `f` of
`kpEisensteinSections D c σ hOpen hπ hA hσ ω` satisfying
`IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f`.
The complex span of their right translates, taken for each `f` separately under the full
preimage of the standard archimedean compact subgroup, must be finite dimensional.

The given `Eis ν f g` must agree in the dominant chamber with the series of every flat
family through `f`. For each `g`, it must be meromorphic in `ν` on the full parameter
space and holomorphic on the common open dense set `U`. Both requirements range over
`f ∈ S`. The ambient function types of `Eis` and the residue `θ` are unchanged. Values
outside `S` play no role. A continuation given on `S` alone need not meet the hypotheses
of the all-sections statement.

## Conclusions

For every continuous nontrivial additive character `ψ` of the adeles trivial on `K`, let
`W` denote `borelWhittakerCoefficient` at the identity with the unipotent lifts attached to
`σ` and the adelic topology of `D`. Thus `W` takes the Whittaker average with conjugate
character and Haar probability measure. For each choice of root characters `χ i j` and
completed L-functions `Λ i j` put

\[
 P_b(ν)=\prod_{i<j}Λ_{ij}(b+n(ν_i-ν_j)),\qquad b=0,1.
\]

For every `f ∈ S` the following assertions hold in the formulation of the statement.

1. The coefficient `W(Eis ν f)` is meromorphic with regular domain `U`. At each `ν₀` with
   `l + Re ν₀` weakly decreasing and every twisted root character
   `χ i j ‖·‖^{n(ν₀_i - ν₀_j)}` distinct from `‖·‖` on the ideles for `i < j`, there is a
   local holomorphic function agreeing with `P₁(ν) W(Eis ν f)` on `U` wherever all the
   shifted factors are analytic.
2. If `ω` is exceptional and `IsKPExceptionalResidue D S Λ Eis U θ` holds, there exists
   a real `a > 0` such that `P₁(ν) → a` and `P₀(ν)⁻¹ P₁(ν) W(Eis ν f) → a W(θ f)`.
   Both limits are taken at zero through `U` where every factor in both products is analytic.

These are parts 1 and 3. The functional equations of part 2 are omitted. As in the
all-sections formulation, the residue coefficient stands for the right side evaluated
via Theorem II.2.2 on pure tensors. This formulation makes sense for each section of `S`
without choosing a tensor factorization. The completed L-functions use Tate's convention.
The constant conversion at complex places cancels in the quotient and rescales `a` and
`θ` inversely, as detailed in the all-sections page. The limit specifies `a` independently
of how a meromorphic representative is assigned values at isolated exceptional arguments.
