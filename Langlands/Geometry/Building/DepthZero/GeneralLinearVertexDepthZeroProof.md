# Proof: depth zero at the vertices of `GL_N`

Module `Langlands.Geometry.Building.DepthZero.GeneralLinearVertexDepthZeroProof`.

The theorem `Langlands.Geometry.Building.generalLinearVertexDepthZero` proves
`Langlands.Geometry.Building.GeneralLinearVertexDepthZeroStatement` at every universe `u`: for
a nonarchimedean local field `F` with residue field `𝓀[F]` of `q` elements, every `N`, every
`D : KPBuildingDatum` of `GL_N` over `F` with `D.SatisfiesGroupAxioms`, with
`K = GL_N(𝒪[F])`, and every vertex facet `x`,

- the special fibre of the neutral model at `x` is connected reductive;
- the finite reductive quotient at `x` has `∏_{i < N} (q ^ N - q ^ i)` elements;
- for every `g ∈ G(F)` with `D.parahoric x = g K g⁻¹`, the radical preimage `P_{x,0+}` is
  normal in `P_x = D.parahoric x`, and `P_x / P_{x,0+} ≃* GL_N(𝓀[F])`, the class of `p` going
  to the reduction of the integral matrix `g⁻¹ p g`.

It adds no premise.

## Proof

The theorem introduces the data of the statement and combines one component result for each
conjunct.

1. **Reductivity.** `GeneralLinearParahoric.isConnectedReductive_neutral_specialFibre_of_vertex`
   (module `Langlands.Geometry.Building.DepthZero.GeneralLinear.VertexReductive`). Its proof is a
   Lie-dimension comparison following Kaletha–Prasad, Proposition 8.4.14: the special fibre has
   Lie dimension `N ^ 2`; the reductive quotient of the facet contains a split torus of rank `N`
   and `N (N − 1)` distinct roots `e_k − e_l`, all derivative roots at the vertex, so its Lie
   dimension is at least `N ^ 2`; a nontrivial unipotent radical would make it smaller, so the
   radical is trivial and the special fibre is isomorphic to the connected reductive quotient.
2. **Order.** `GeneralLinearDepthZero.vertex_card_finiteReductiveQuotientGroup` (module
   `Langlands.Geometry.Building.DepthZero.GeneralLinear.DepthZeroQuotient`). A conjugating `g`
   exists by `generalLinearVertexParahoric`; the reductive quotient's points are in bijection with
   `P_x / P_{x,0+}` (`GeneralLinearDepthZero.card_finiteReductiveQuotientGroup`), which is
   `GL_N(𝓀[F])` by step 3, of order `∏_{i < N} (q ^ N - q ^ i)` (`Matrix.card_GL_field`).
3. **The quotient.** `GeneralLinearDepthZero.vertex_quotientEquiv` (same module). The reduction
   `r : P_x → GL_N(𝓀[F])`, `p ↦ (g⁻¹ p g mod ϖ)`, is surjective with open pro-`p` kernel
   `g K⁺ g⁻¹ ∩ P_x`. By the one-group axioms the reduction onto the facet's reductive quotient is
   also surjective with open pro-`p` kernel `P_{x,0+}`. Neither `GL_N(𝓀[F])` nor the connected
   reductive quotient has a nontrivial normal `p`-subgroup
   (`IsConnectedReductive.normal_pGroup_eq_bot`, module
   `Langlands.GroupScheme.Rational.FiniteFieldNormalPSubgroup`), so the two kernels coincide
   (`IsProPSubgroup.ker_eq_ker`, module `Langlands.GroupTheory.ProPKernelComparison`), and `r`
   induces the isomorphism.

The proof never compares the neutral model at `x` with the standard model `GL_N` over `𝒪[F]`:
the two reductions are compared through their kernels only.

## Source

Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach*, Cambridge University
Press, 2023 (PDF page = printed page + 31): Proposition 8.4.14 (printed p. 306, PDF p. 337),
§13.2.6 (printed p. 470, PDF p. 501) and 15.1.33 (printed p. 524, PDF p. 555). Literature ID
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`. The Lean proof follows the
route described above.
