# Renard VI.3.4: condition (KF) on the actual norm kernel, proof

`Langlands.CuspidalSupport.rationalNormKernelFixedLevelFiniteness` proves exactly
`Langlands.CuspidalSupport.RationalNormKernelFixedLevelFinitenessStatement.{uF, uV}`
(module `Langlands.Representation.CuspidalSupport.RationalNormKernelDecompositionStatement`).
The field universe `uF` and the representation-carrier universe `uV` are
independent. [Statement](RationalNormKernelDecompositionStatement.md)

The theorem has no hypotheses, and its scope is the whole statement. It covers
every nonarchimedean local field `F` of any characteristic, every connected
reductive group scheme `G` over `F`, every maximal split torus `i : T ⟶ G` and
every generic cocharacter `ν`. The point group `G(F)` carries the canonical
topology `rationalPointTopology F G.X`, together with the statement's premises:
local compactness, `NonarchimedeanGroup`, the Hausdorff property,
`StandardCocharacterStatement`, `HasRelativeRootSystem i` and closedness of
the actual unipotent point subgroups. Rank zero and an empty root system are
included. Let `H` be `Plancherel.rationalCommonNormKernel G`, the common kernel
of the normalized norms of all actual rational algebraic characters, with the
subspace topology inherited from `G(F)`. For every compact open subgroup `K` of
`H` the theorem proves that
`(CompactCoefficientClass.fixedStratum K.toSubgroup).Finite`. The theorem uses
only the axioms `propext`, `Classical.choice` and `Quot.sound`.

The statement module also states the norm-kernel category decomposition
`RationalNormKernelCategoryDecompositionStatement`. This module does not prove
that statement.

## Imported results

- `Langlands.CuspidalSupport.rationalNormKernelUniformSupport` (module
  `Langlands.Representation.CuspidalSupport.RationalNormKernelUniformSupportProof`)
  proves `RationalNormKernelUniformSupportStatement.{uF, uV}`, without
  hypotheses. Its binders are those of the target, and its conclusion for a
  compact open subgroup `K` of `H` is
  `CompactCoefficientClass.HasUniformFixedLevelCoefficientSupport K.toSubgroup`.
  [Common support](RationalNormKernelUniformSupportProof.md)
- `Langlands.CompactCoefficientClass.fixedStratum_finite_of_uniformSupport`
  (module `Langlands.Representation.CompactCoefficient.UniformSupportFinitenessProof`)
  works for any topological group with its Borel σ-algebra and a left Haar
  measure `μ`, and any compact open subgroup `N`. It derives
  `(fixedStratum N.toSubgroup).Finite` from
  `HasUniformFixedLevelCoefficientSupport N.toSubgroup`.
  [Finiteness from common support](../CompactCoefficient/UniformSupportFinitenessProof.md)
- `Langlands.Plancherel.isOpen_rationalCommonNormKernel` (module
  `Langlands.Representation.Plancherel.RationalNormKernelTopology`) proves that
  `H` is open in `G(F)` for the canonical topology. Its proof needs no
  topology premise on `G(F)`.

## The implemented argument

After introducing the binders, the proof first sets up the instances the
statement builds on. It takes `IsAffineHom` and smoothness from connected
reductivity, takes affineness of `G.X.left` from `isAffine_of_isAffineHom`,
and takes the monomorphism property of `i` from the split subtorus property.
It then installs `rationalPointTopology F G.X` on `G(F)`, exactly as the
statement does. Next it introduces the premises, the remaining data and the
compact open subgroup `K` of `H` with `hK : IsCompact (K : Set H)`.

1. **Measure on the kernel.** `H` receives the Borel σ-algebra `borel H`, and
   `BorelSpace H` holds by `rfl`. `H` is locally compact by
   `IsOpen.locallyCompactSpace`, applied to `isOpen_rationalCommonNormKernel`
   and the statement's local-compactness premise on `G(F)`. `H` is a
   topological group in the subspace topology, because `G(F)` is one.
   Instance search finds the topological-group structure of `G(F)` in the
   statement's `NonarchimedeanGroup` premise; no global instance supplies it.
   So `MeasureTheory.Measure.haar` on `H` is a left Haar measure. This measure
   exists only inside the proof; the conclusion mentions no measure.
2. **One common support.** `rationalNormKernelUniformSupport` is applied to the
   same data `F, G, hG, T, i, hi, ν` and the same premises, to `K` and to
   `hK`. It gives one compact set `C ⊆ H`, chosen before any representation.
   For every `IrreducibleCompactCoefficientRep` `D` of `H`, every `K`-fixed
   vector `v` of `D` and every algebraic-dual functional `ℓ` on `D` that is
   invariant under `K`, the set `C` contains the support of
   `g ↦ ℓ (D(g⁻¹) v)`.
3. **Finiteness.** `fixedStratum_finite_of_uniformSupport` is applied to the
   Haar measure of step 1, to `K` with `hK`, and to the common support of
   step 2. Its conclusion is the conclusion of the target, literally.

Universe levels are instantiated as `rationalNormKernelUniformSupport.{uF, uV}`.
`fixedStratum_finite_of_uniformSupport` is used at the group universe `uF` of
`H` and the carrier universe `uV`.

## Comparisons used

**Group.** The target is condition (KF) of IV.1.7 for the group `H` itself:
`K` is a compact open subgroup of `H`, and the representations are smooth
representations of `H`. Both imported theorems are stated for the same group
`H` and the same `K`. So this module transports nothing through the inclusion
`H → G(F)`. The proof of `rationalNormKernelUniformSupport` does the
ambient-group work: it maps `K` into `G(F)` along the actual inclusion and
picks a smaller common level there (see its page).

**Topology.** The topology on `H` is the subtype topology of
`rationalPointTopology F G.X`, the topology fixed by the statement. Both the
openness of `K` and the compactness `hK` refer to it, and both are passed
unchanged to the two imported theorems.

**Coefficients and the smooth dual.** The class quotient
`CompactCoefficientClass` (module
`Langlands.Representation.CompactCoefficient.Classes`) consists of irreducible
smooth complex representations of `H` with carriers in `Type uV`, satisfying
`HasCompactSmoothDualCoefficients`: every coefficient `matrixCoefficient ρ ℓ v`
has compact support, for every vector `v` and every smooth vector `ℓ` of the
algebraic dual action. The common support of step 2 bounds the inverse
coefficients `g ↦ ℓ (ρ(g⁻¹) v)`, where `v` is `K`-fixed and `ℓ` is a
`K`-invariant algebraic-dual functional. Such an `ℓ` is a smooth vector of the
dual action because `K` is open (`isSmoothVector_dual_of_invariant`). These
functionals are therefore Renard's `K`-fixed vectors of the contragredient.
An inverse coefficient of this kind is bi-invariant under `K`.

Inside `fixedStratum_finite_of_uniformSupport`, consider the space
`supportedBiInvariant K C` of `K`-bi-invariant test functions on `H` supported
in `C`. It is finite-dimensional (`finiteDimensional_supportedBiInvariant`)
and the same space for every class. For each class with a nonzero `K`-fixed
vector, `exists_separating_corner_element_supported` produces one such
function. It is an inverse coefficient against a `K`-invariant functional and
a fixed vector, so it lies in `C` by the common support. Its Haar Hecke corner
action is nonzero on that class. It is zero on every non-isomorphic compact
irreducible class, because intertwining maps between distinct classes vanish.
These functions are linearly independent. Only finitely many classes can
occur, because the space is finite-dimensional.

**Isomorphism classes.** The finite set is the published
`CompactCoefficientClass.fixedStratum K.toSubgroup`, a set of classes in the
quotient by actual isomorphism in the full subcategory. Membership is
`HasFixedVector K`: the actual fixed-vector submodule of a representative is
not `⊥`. The quotient construction shows that this condition does not depend
on the representative. The finiteness proof picks a representative `c.out` of
each class, identifies membership through `ofRep c.out = c` and
`hasFixedVector_ofRep`, and returns finiteness of the original set. It does not
replace the classes by representatives, by a substitute type or by inertia
classes.

## Comparison with the source

The source is David Renard, *Représentations des groupes réductifs p-adiques*,
French edition dated 9 July 2026 (source ID
`renard-2026-representations-groupes-reductifs-padiques`). Condition (KF)
comes from IV.1.7, printed p.95 / PDF p.101, and is verified for the group
`⁰G` in the proof of VI.3.4, printed pp.145–146 / PDF pp.151–152. Here `⁰G`
is the norm kernel `H`.

Renard fixes a compact open `K` and a compact irreducible representation `σ`
of `⁰G`. He chooses an irreducible representation of `G` whose restriction
contains `σ` (remark to VI.2.3), which is then supercuspidal. VI.2.4 bounds
its coefficients modulo the centre on one compact set depending only on `K`,
and the implication (b)⇒(c) in the proof of VI.2.1 makes their restrictions to
`⁰G` compactly supported, in a set `Ω₁`. The `K`-bi-invariant coefficients then
lie in the finite-dimensional space `𝒟(Ω₁, K)`, and orthogonality of
coefficients of compact irreducible representations (Corollary IV.3.3) bounds
the number of classes.

The final step of the Lean proof follows this pattern. It uses one
finite-dimensional space of `K`-bi-invariant functions with a common support
and separates the classes in it. Separation goes through the Haar Hecke corner
and the vanishing of intertwining maps between inequivalent classes, not
through the orthogonality relations themselves. Renard writes coefficients as
`g ↦ λ(π(g) v)`, the Library as inverse coefficients `g ↦ ℓ(π(g⁻¹) v)`. The two
supports are inverse to each other, and the common set is stated for the
inverse coefficients. The common support itself is not obtained from Renard's
ambient supercuspidal extension. `rationalNormKernelUniformSupport` proves it
on the kernel, through a Hecke sandwich at a smaller common level, as its
page describes.
