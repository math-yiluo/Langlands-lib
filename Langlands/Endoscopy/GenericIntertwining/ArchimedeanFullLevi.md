# Levi subgroups of the archimedean full even orthogonal groups and their outer orbits

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504, source `agikms-2410-13504-v3-pdf`), §1.7 and
§2.5, treat the full orthogonal group $\mathrm{O}_{2n}$ through its special orthogonal subgroup:
a tempered representation of a standard Levi subgroup
$\mathrm{GL}_{n_1}\times\cdots\times\mathrm{GL}_{n_r}\times\mathrm{O}_{2n_0}$ is described by the
tempered inducing data of the Levi subgroup
$\mathrm{GL}_{n_1}\times\cdots\times\mathrm{GL}_{n_r}\times\mathrm{SO}_{2n_0}$ of
$\mathrm{SO}_{2n}$ and the action of the outer automorphism, conjugation by a reflection
$\varepsilon \in \mathrm{O}_{2n}\setminus\mathrm{SO}_{2n}$, on them.

This module proves that description for the archimedean even orthogonal groups of the Library
and the standard flags with labels `cutLabel .sp c.widen`, `c : EvenOrthogonal.Cuts m`, of the
module `Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenLeviFactors`: real
$\mathrm{O}(m+1,m+1)$ (`split = true`), $\mathrm{O}(m+2,m)$ (`split = false`) and complex
$\mathrm{O}_{2m+2}$. The reflection `ε` is the Library's middle reflection `epsilon m split K`
(`evenCharts`), the full Levi subgroup is the Library's `Component.Realized.fullLevi`: the Levi
subgroup of the special orthogonal flag together with its translate by `ε`, and the restriction
and its constituents are the component descent of the module
`Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentTempered`.

## Tensor realizations and block models twisted by automorphisms

* `TensorRealization.comapFactors`: if `R` realizes `π` as the completed tensor product of the
  `τ i`, `U` is a surjective isometry from the space of `π` onto that of `π'`, and
  `π' g ∘ U = U ∘ π (γ g)` for automorphisms `γ i` of the factors acting coordinatewise, then
  `U ∘ R` realizes `π'` as the completed tensor product of the `τ i ∘ γ i`.
* `LeviFactor.residualHom β`: the automorphism of the `Option`-indexed family of factors that is
  `β` on the residual factor and the identity on the blocks; `LeviFactor.continuous_residualHom`.
* `IsHilbertBlockModel.twist`: if `π` has the block model `τ, σ` along `e`, `U` is a surjective
  isometry onto `π'` with `π' g ∘ U = U ∘ π (α g)`, and `α (e p) = e (p.1, β p.2)`, then `π'`
  has the block model `τ, σ ∘ β`. It applies `comapFactors` with `LeviFactor.residualHom β`.

## The middle reflection in the Levi subgroup

The widened cuts `c.widen` put both middle coordinates `mid m` and `mid' m` into the residual
block: `middlePos_resCoord_mid`, `middlePos_resCoord_mid'` (the residual coordinates of the
middle coordinates of the residual group are the middle coordinates), `middlePos_resCoord_inj`
and `cutLabel_mid_eq` (both middle coordinates carry the same label).

* `midPerm m split` and `midSign m K split`: the permutation and the signs of the middle
  reflection, the exchange of the two middle coordinates with trivial signs in the split case and
  the identity with the sign $-1$ on `mid' m` in the definite case;
  `reflection_eq_monomial` writes `reflection k split K` as the monomial matrix with these data.
  `midPerm_of_ne`, `midSign_of_ne`, `midPerm_cellPos`, `midSign_cellPos`, `cellPos_inl_ne_mid`
  and `cellPos_inr_ne_mid` locate them in the block coordinates.
* `leviHom_reflection`: the middle reflection of the group of size $2m+2$ is the block matrix
  `LeviBlocks.leviHom .sp c.widen K (1, resEquiv c K (reflection (m - c.last) split K))` with
  identity blocks and the middle reflection of the residual group. Hence the full Levi subgroup
  is the group of block matrices with blocks in $\mathrm{GL}_{\mathrm{width}\,k}$ and residual
  block in the residual orthogonal group $\mathrm{O}_{2(m-c.\mathrm{last})+2}$; this file does not
  construct that isomorphism.
* `reflection_conj_leviHom`: conjugation by the middle reflection sends the block matrix with
  blocks `a` and residual block `resEquiv c K h` to the block matrix with blocks `a` and
  residual block `resEquiv c K (ε₀ * h * ε₀⁻¹)`, where `ε₀ = reflection (m - c.last) split K`.
* `continuous_epsilonTwist`: the Library's conjugation `epsilonTwist k split K` of the special
  orthogonal group by the middle reflection is continuous.
* `even_stable_parabolic`: the middle reflection lies in the ambient parabolic subgroup of the
  flag `specialFlag m split K hp (cutLabel .sp c.widen) _`, by the Library's `stable_parabolic`
  and `cutLabel_mid_eq`.
* `leviCharts_τ_evenLeviEquiv`: the involution `τ` of the Levi charts
  `(evenRealized m split K hp).leviCharts` (conjugation by `ε` on the Levi subgroup of the special
  orthogonal flag) is, in the coordinates `evenLeviEquiv` of
  `∏_k GL_{width k} × SO_{2(m - c.last) + 2}`, the identity on the blocks and `epsilonTwist` on
  the residual factor.

## The outer orbit of the inducing data

* `component_action_mul_ε`, `component_action_ε_ε`: for a group with an open subgroup and a
  complementary involution `ε` (the Library's `SmoothModel.Component`) and a Hilbert
  representation `π`, `π (inc h) (π ε y) = π ε (π (inc (τ h)) y)` and `π ε (π ε y) = y`;
  `leviCharts_action_ε` and `leviCharts_action_ε_ε` specialize them to the Levi charts.
* `onSubgroup_outer`: if `π` is a unitary representation of the full Levi subgroup and its
  restriction `(leviCharts).onSubgroup π` has the block model `τ, σ` along `evenLeviEquiv`, then
  the restriction also has the block model `τ, σ ∘ ε`, where `σ ∘ ε` is
  `σ.comap (epsilonTwist (m - c.last) split K)`. The isometry is `π ε`, and
  `IsHilbertBlockModel.twist` applies with `leviCharts_τ_evenLeviEquiv`.
* `part_outer`: if `V` and `W` are constituents of the restriction (`Component.Constituent`)
  with `π ε V = W` and the realization `part π hV` of `V` has the block model `τ, σ`, then
  `part π hW` has the block model `τ, σ ∘ ε`. The isometry is `π ε` restricted to `V`, with
  values in `W`.
* `levi_tempered_cases`: for any realized component `r : c.Realized S R`, parabolic pair `P` with
  `c.ε` in its ambient parabolic subgroup, and irreducible representation `π` of
  `r.fullLevi P hp` that is tempered in the sense of `Component.Tempered` (unitary, with
  coefficients of `K`-finite vectors in $L^p$, $p > 2$, for the Haar measure `μ` of the zero group
  of the Levi group carried to both cosets of the Levi subgroup), either the restriction to the
  Levi subgroup is irreducible and tempered, or there is a constituent `V` such that `V` and `Vᗮ`
  are irreducible tempered constituents exchanged by `π ε`. It is `Component.Tempered.cases`
  with the Library's `Realized.compact` and `Realized.levi_compact`.

## Real and complex full orthogonal Levi subgroups

The statements take as hypothesis `hGL : TemperedGLParameterStatement` of the module
`Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactorParameters`: an irreducible unitary
representation of `GL_n(ℝ)` or `GL_n(ℂ)` tempered for a Haar measure on its zero group has a
bounded Langlands parameter in the Library's archimedean correspondence. This file does not
prove that statement.

* `fullReal_outer_cases`: let `π` be an irreducible representation of the full Levi subgroup of
  `specialFlag m split ℝ _ (cutLabel .sp c.widen) _` in real $\mathrm{O}(m+1,m+1)$ or
  $\mathrm{O}(m+2,m)$, tempered (`Component.Tempered`) for a Haar measure `μ` on the zero group
  of `specialRealLevi m split c` and the maximal compact subgroup of the full orthogonal group
  intersected with the full Levi subgroup. Then either
  1. the restriction to the Levi subgroup of the special orthogonal flag is irreducible and has
     block models `τ, σ` and `τ, σ ∘ ε` along `evenLeviEquiv`, where every block `τ k` satisfies
     `IsIrreducibleUnitaryTempered (glReal (c.widen.width k))` and has a bounded real Langlands
     parameter (`IsRealHilbertParameter`, `IsBoundedReal`), `σ` satisfies
     `IsIrreducibleUnitaryTempered (specialReal (m - c.last) split)`, and `σ` is equivalent to
     `σ ∘ ε`; or
  2. there is a constituent `V` of the restriction such that `V` and `Vᗮ` are constituents
     exchanged by `π ε`, `part π hV` has the block model `τ, σ` and `part π hW` the block model
     `τ, σ ∘ ε`, with blocks as in the first case and both `σ` and `σ ∘ ε` irreducible unitary
     tempered representations of `specialReal (m - c.last) split`.
* `fullComplex_outer_cases`: the same for complex $\mathrm{O}_{2m+2}$, with `specialComplexLevi
  m c`, `glComplex`, bounded complex Langlands parameters and `specialComplex (m - c.last)`.

The proofs combine `levi_tempered_cases` with `specialReal_exists_temperedBlocks` (or its complex
counterpart) for the restriction or for `V`, `onSubgroup_outer` or `part_outer` for the twisted
model, `IsHilbertBlockModel.isEquivalent` for the equivalence of `σ` and `σ ∘ ε` in the first case, and
`specialReal_blocks_of_isTempered` for `σ ∘ ε` in the second case.

Not treated here: an explicit isomorphism of the full Levi subgroup with
$\prod_k \mathrm{GL}_{\mathrm{width}\,k}\times\mathrm{O}_{2(m-c.\mathrm{last})+2}$, the
inequivalence of `σ` and `σ ∘ ε` in the second case, the Siegel-type flags of the split group
whose last block contains the middle coordinates, and the assembly of the Levi parameter.
