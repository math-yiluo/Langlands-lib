# The special fibre at a vertex of `GL_N` building data is reductive

Module `Langlands.Geometry.Building.DepthZero.GeneralLinear.VertexReductive`, namespace
`Langlands.Geometry.Building.GeneralLinearParahoric`.

- `eq_of_rootCharacter_eq`: for `k ≠ l`, the character `e_k − e_l` of the diagonal torus
  determines `k` and `l`; the proof evaluates both sides of the equality at the coordinates `k`
  and `l` through `splitTorus.characterLatticeEquiv`.
- `isConnectedReductive_neutral_specialFibre_of_vertex`: let `D` be KP building data of `GL_N`
  over a nonarchimedean local field `F` satisfying the group axioms (`D.SatisfiesGroupAxioms`),
  and `x` the facet `{y}` of a vertex `y`. Then the special fibre of the neutral component of the
  integral model `D.models.facetModels.model x` is connected reductive.

For `GL_N` every vertex is hyperspecial, and this is the "if" direction of Kaletha–Prasad,
Proposition 8.4.14, for `GL_N`: the neutral model at a hyperspecial vertex has reductive special
fibre. The proof below follows the dimension comparison of that proposition,
`dim G = dim S + #Φ` against `dim S + #Φ_F` for the reductive quotient, with Lie dimensions in
place of dimensions and the roots of the quotient supplied by the axioms of `D`.

## Proof

Write `G_x` for the special fibre and `D.quotients.quotient x` for the quotient data at `x`, with
radical inclusion `R_u → G_x`, projection `G_x → Ḡ` and reductive quotient `Ḡ`; the group
axioms say that `R_u` is a smooth connected unipotent radical, that the projection is an fppf
quotient by the range of `R_u`, and that the quotient is connected reductive.

1. *Dimension of `G_x`.* The neutral component is a smooth integral model of `GL_N`, so
   `Lie.dimension G_x = N ^ 2` (`IntegralModel.lieDimension_specialFibre_eq`,
   `GeneralLinear.lieDimension_groupScheme`).
2. *A split torus of rank `N` in the quotient.* The vertex is a point `x₀` of an apartment
   translated by some `g`; the integral torus `T` attached by `D.models.torus` has special fibre
   mapping to a maximal split torus of the reductive quotient (the common-tori clause of the
   axioms, with the transition morphism from `x` to itself the identity by
   `IntegralModel.Hom.hom_eq`). Its cocharacter lattice is that of the maximal split torus of
   `D`, which is conjugate to the diagonal torus (`maximalSplitTorusConjugacy`), so it has rank
   `N` (`IsSplitTorus.finrank_lieKernel_eq_cocharacter`).
3. *`N (N − 1)` roots.* After transport to building data whose torus is the diagonal torus
   (`BuildingTransportPackage.based`), the root values at the vertex are `y_k − y_l` with
   integers `y_k` (`exists_intCast_sub_of_isVertex`), so for each `k ≠ l` some affine root with
   derivative `e_k − e_l` vanishes at the vertex (`exists_affineRoot_eq`). Thus every `e_k − e_l`
   is a derivative root of the facet (`congr_mem_facetDerivativeRoots_iff` transports this
   back). The derivative-root clause of the axioms identifies the specializations of these roots
   with roots of the torus in the reductive quotient; they are pairwise distinct by
   `eq_of_rootCharacter_eq`. Hence `Lie.dimension Ḡ ≥ N + N (N − 1) = N ^ 2`
   (`lieDimension_torus_add_card_le_lieDimension`).
4. *The radical is trivial.* If the range of `R_u` were not trivial, then
   `Lie.dimension Ḡ < Lie.dimension G_x = N ^ 2`
   (`RelativeRoot.IsFppfQuotient.lieDimension_lt_of_nontrivial_connected_kernel`), contradicting
   step 3.
5. *Conclusion.* An fppf quotient by the trivial subgroup is an isomorphism
   (`RelativeRoot.IsFppfQuotient.isoOfBot`), so `G_x` is isomorphic to the connected reductive
   quotient (`IsConnectedReductive.of_iso`).

The Lie-dimension comparison proves that the projection from the neutral special fibre to its
reductive quotient has trivial kernel.

## Sources

- Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach*, Cambridge University
  Press, 2023: Proposition 8.4.14 (printed p. 306, PDF p. 337). Literature ID
  `kaletha-prasad-2023-bruhat-tits-new-approach`.
