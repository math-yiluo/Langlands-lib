# Tempered inducing data of archimedean even orthogonal Levi subgroups

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504, source `agikms-2410-13504-v3-pdf`), §2.5, p. 44,
write an irreducible tempered representation of a standard Levi subgroup
$M = \mathrm{GL}_{n_1}(F)\times\cdots\times\mathrm{GL}_{n_r}(F)\times G_0$ of a classical group
as $\tau_1\boxtimes\cdots\boxtimes\tau_r\boxtimes\pi_0$ with irreducible tempered factors.
They write $\phi_{\tau_i}$ and $\phi_{\pi_0}$ for the individual Langlands parameters.
Section 1.7, p. 25, uses the parameter of the tempered representation of $M$ in
normalization. Here the identification and boundedness of the general linear
parameters follow from the hypothesis `TemperedGLParameterStatement`.

This module proves this description for the standard Levi subgroups
$\prod_k \mathrm{GL}_{\mathrm{width}\,k}\times\mathrm{SO}_{2(m-c.\mathrm{last})+2}$ of the
archimedean even special orthogonal groups of the module
`Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenLeviFactors`: real
$\mathrm{SO}(m+1,m+1)$ and $\mathrm{SO}(m+2,m)$ (`specialReal m split`) and complex
$\mathrm{SO}_{2m+2}$ (`specialComplex m`), for the flags with labels `cutLabel .sp c.widen`,
`c : EvenOrthogonal.Cuts m`, identified with the product by `evenLeviEquiv`. It is the even
orthogonal counterpart of the modules `ArchimedeanLeviTempered` and
`ArchimedeanLeviBlockParameters` (symplectic, odd orthogonal and unitary groups), whose general
results it applies: `IsHilbertBlockModel.isTempered_factor`, `leviHom_star_mul_self`,
`exists_ne_zero_mem_kFiniteVectors` and the predicate `IsIrreducibleUnitaryTempered`.

Temperedness is the Library's `IsTempered R π μ`: unitarity on the zero group and coefficients
of `K`-finite vectors in $L^p$ of the zero group for all $p > 2$ (Knapp 1986, §VII.11 and
Theorem 8.53 (a)).

## The Levi groups

* `specialRealLevi m split c` is the Levi group, as a real reductive group, of the flag pair
  `specialFlag m split ℝ _ (cutLabel .sp c.widen) (evenPerm_widen m split c)` of real
  $\mathrm{SO}(m+1,m+1)$ (`split = true`) or $\mathrm{SO}(m+2,m)$ (`split = false`); its
  underlying group is the Levi subgroup `(specialFlag …).pair.leviSubgroup`.
* `specialComplexLevi m c` is the same for `specialFlag m true ℂ _ (cutLabel .sp c.widen) _` of
  complex $\mathrm{SO}_{2m+2}$.

Both are reducible abbreviations of `(specialFlag …).pair.leviGroup`.

## Maximal compact subgroups

* `resEquiv_star_mul_self`: if the reindexed residual block `resEquiv c K h` satisfies
  $X^* X = 1$, so does `h`; `resEquiv` is the reindexing algebra equivalence
  `Matrix.reindexAlgEquiv` along `resCoord c`, which is injective and commutes with `star`.
* `evenLeviEquiv_symm_mem_maximalCompact`: for an `RCLike` field `K`, an element of the maximal
  compact subgroup of the Levi group
  `(specialFlag m split K hp (cutLabel .sp c.widen) _).pair.leviGroup` has coordinates
  `(evenLeviEquiv c split hp hreal).symm g` with unitary blocks, $g_k^* g_k = 1$, and residual
  coordinate in the maximal compact subgroup of
  `specialGroup _ (evenModel (m - c.last) split K hp') rfl`. The Levi group's maximal compact
  subgroup consists of the elements with $g^* g = 1$ (`ParabolicPair.leviGroup_maximalCompact`,
  `RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self`), and the block matrix lemma
  `leviHom_star_mul_self` gives the blocks.

## Tempered factors

* `specialReal_isTempered_factors`: let `π` be a nonzero Hilbert representation of the Levi
  subgroup of `specialFlag m split ℝ _ (cutLabel .sp c.widen) _`, tempered for a Haar measure
  `μ` on the zero group of `specialRealLevi m split c`, with a block model `τ, σ` along
  `evenLeviEquiv` (`IsHilbertBlockModel`). Then every `τ k` is tempered for `glReal (c.widen.width k)`
  and every Haar measure on its zero group $\{g : |\det g| = 1\}$, and `σ` is tempered for
  `specialReal (m - c.last) split` and every Haar measure on its zero group.
* `specialComplex_isTempered_factors`: the same for `specialFlag m true ℂ _ _ _` and
  `specialComplexLevi m c`, with `glComplex (c.widen.width k)` and `specialComplex (m - c.last)`.

Both apply `IsHilbertBlockModel.isTempered_factor` with the maximal compact subgroups of the
factors; the coordinates of the maximal compact subgroup of the Levi group lie in them by
`evenLeviEquiv_symm_mem_maximalCompact` (for `GL_n(ℝ)` the conjugate transpose is the
transpose).

## Blocks and their parameters

The parameter statements take as hypothesis `hGL : TemperedGLParameterStatement` of the module
`Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactorParameters`: an irreducible unitary
representation of `GL_n(ℝ)` or `GL_n(ℂ)` tempered for a Haar measure on its zero group has a
bounded Langlands parameter in the Library's archimedean correspondence (`IsRealHilbertParameter`
with `IsBoundedReal`, `IsComplexHilbertParameter` with `IsBoundedComplex`). This file does not
prove that statement.

* `specialReal_blocks_of_isTempered`: for `π` irreducible and unitary, tempered for a Haar
  measure on the zero group of the Levi group, and a block model `τ, σ` along `evenLeviEquiv`,
  every `τ k` satisfies `IsIrreducibleUnitaryTempered (glReal (c.widen.width k))` and has a
  bounded real Langlands parameter, and `σ` satisfies
  `IsIrreducibleUnitaryTempered (specialReal (m - c.last) split)`. Unitarity and irreducibility
  of the factors come from `TensorRealization.isUnitary_factor` and
  `TensorRealization.isIrreducible_factor` applied to the pulled back representation
  (`isUnitary_leviPullback`, `isIrreducible_leviPullback`), temperedness from
  `specialReal_isTempered_factors`, and the parameters from `hGL` with the Haar measure of the
  zero group of `GL_n(ℝ)`.
* `specialComplex_blocks_of_isTempered`: the same for complex $\mathrm{SO}_{2m+2}$, with
  `glComplex` and bounded complex Langlands parameters.
* `specialReal_exists_temperedBlocks`: every irreducible unitary representation `π` of the Levi
  subgroup, tempered for a Haar measure on the zero group, has a block model `τ, σ` along
  `evenLeviEquiv` (from `specialReal_exists_isHilbertBlockModel`) whose blocks and residual
  factor are as in `specialReal_blocks_of_isTempered`.
* `specialComplex_exists_temperedBlocks`: the complex counterpart.

Not treated here: the Siegel-type flags of the split group whose last block contains the middle
coordinates, the full orthogonal groups, and the assembly of the Levi parameter from the
parameters of the blocks and of the residual factor.
