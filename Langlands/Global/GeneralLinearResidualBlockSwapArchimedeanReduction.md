# The block-swap intertwining integral as an archimedean integral of semilocal integrals

Throughout, `F` is a number field, `N = r + t + 2`, `GLG` is the general linear group
scheme of rank `N` over `F`, `Mat` is the additive group of adelic `(t + 1) × (r + 1)`
matrices and `MatInf` the additive group of `(t + 1) × (r + 1)` matrices over the infinite
adeles `F_∞`, each with its Borel σ-algebra. For a finite place `v`, `LocalMat v` is the group
of `(t + 1) × (r + 1)` matrices over the completion `F_v`, and `localBlockSwapMeasure r t v`
is its additive Haar measure for which the integral matrices have volume one. For a finite set
`S` of finite places:

- `integralOutside F r t S` is the set of adelic matrices whose entries are integral at every
  finite place outside `S`;
- `localMatricesHom r t S` sends a family `X : Π v : S, LocalMat v` to the adelic matrix with
  component `X v` at each `v ∈ S` and `0` at every other place, including the archimedean
  places (`GeneralLinearResidualBlockSwapSemilocalFubini`);
- `blockSwapSemilocalIntegral r t S φ s g Z` is the integral of
  `X ↦ blockSwapTwistedKernel φ s g (localMatricesHom r t S X + Z)` for
  `Measure.pi (fun v : S => localBlockSwapMeasure r t v)`
  (`GeneralLinearResidualBlockSwapSemilocalIntegral`).

Here `blockSwapTwistedKernel φ s g Y = φ_s(w u'(Y) g)` with `w = openCellWeyl F r t`,
`u'(Y) = openCellUnipotent F r t Y = [[I_(t+1), Y], [0, I_(r+1)]]` and `φ_s` the twist of `φ`
by the `s`-th power of the block height. `archimedeanPart F r t Y` is the archimedean
component `Y_∞` of an adelic matrix, `archimedeanMatrix F r t X` is the adelic matrix with
archimedean component `X` and component `0` at every finite place, and
`archimedeanOpenCellHaar F r t` is a Haar measure on `MatInf`.

## Invariance of the kernel

`blockSwapTwistedKernel_add_of_integral` assumes that the additive adele quotient of `F` is
compact, `IsSection T T' φ` and `IsSphericalOutside F r t S φ` for cuspidal realizations `T`,
`T'` of ranks `r + 1` and `t + 1`, and that the point `g` of `GL_N(𝔸)` has component in
`GL_N(𝒪_w)` at every finite place `w ∉ S`. For an adelic matrix `Z` whose entries have
archimedean component `0`, whose component at every `v ∈ S` is `0`, and whose entries are
integral at every finite place `v ∉ S`, it proves

```
blockSwapTwistedKernel φ s g (Y + Z) = blockSwapTwistedKernel φ s g Y
```

for every complex `s` and every adelic matrix `Y`.

Proof: `u'(Y + Z) = u'(Y) u'(Z)` (`openCellUnipotent_add`), so
`w u'(Y + Z) g = w u'(Y) g a` with `a = g⁻¹ u'(Z) g`. The archimedean component of `a` is `1`
(`infinite_openCellUnipotent`), its component at every `v ∈ S` is `1`
(`comp_openCellUnipotent` with `intertwiningUnipotent` at `0`), and its component at every
`v ∉ S` lies in `GL_N(𝒪_v)` as a product of `g_v⁻¹`, `u'(Z_v)` (`comp_openCellUnipotent_mem`)
and `g_v`. Hence `a` lies in the standard maximal compact subgroup
(`mem_standardCompact_iff`, `FiniteAdelicGL.mem_standardIntegral_iff_local`), so the height
power is unchanged (`heightPower_mul_compact`), and `φ` is unchanged by
`mul_invariant_of_components`, applied with the open subgroup `J` of right invariance from
`IsSection` (the components of `a` at the places of `S` are `1 ∈ J`).

## The semilocal integral at an integral point

`fst_localMatricesHom` records that every entry of `localMatricesHom r t S X` has archimedean
component `0`.

`blockSwapSemilocalIntegral_eq_archimedeanMatrix`, under the hypotheses of the previous
section, proves for every `Z ∈ integralOutside F r t ∅` (integral at every finite place)

```
blockSwapSemilocalIntegral r t S φ s g Z
  = blockSwapSemilocalIntegral r t S φ s g (archimedeanMatrix F r t (archimedeanPart F r t Z)).
```

Proof: put `A = archimedeanMatrix F r t (archimedeanPart F r t Z)`, `Z_S v = Z_v` for
`v ∈ S`, and `Z' = Z - A - localMatricesHom r t S Z_S`. Then `Z'` has archimedean component
`0`, component `0` at every `v ∈ S` and integral components at every `v ∉ S`
(`matrixComponent_sub`, `matrixComponent_archimedeanMatrix`,
`matrixComponent_localMatricesHom`, `mem_integralOutside_iff`), and
`localMatricesHom r t S X + Z = localMatricesHom r t S (X + Z_S) + A + Z'`. The invariance of
the kernel removes `Z'`, and the translation `X ↦ X + Z_S` preserves the product of the local
Haar measures (`integral_add_right_eq_self`).

## From the integral matrices to the archimedean matrices

`exists_setIntegral_integralOutside_comp_archimedeanPart` assumes that the additive adele
quotient of `F` is compact and proves that there is `κ : ℝ≥0` with `κ ≠ 0` such that for every
`G : MatInf → ℂ` that is almost everywhere strongly measurable for
`archimedeanOpenCellHaar F r t`,

```
∫ Y in integralOutside F r t ∅, G (archimedeanPart F r t Y) ∂rectangleMeasure F (t + 1) (r + 1)
  = κ * ∫ X, G X ∂archimedeanOpenCellHaar F r t.
```

Proof: `exists_setIntegral_comp_archimedeanPart` gives this identity for the Haar measure
`openCellHaar F r t` on `Mat`, applied to the open set `integralOutside F r t ∅`
(`isOpen_integralOutside`), which contains `0`, is stable under adding archimedean matrices
(`matrixComponent_archimedeanMatrix_add`) and has entries with integral finite components
(`mem_integralFiniteAdeles`). The measure `rectangleMeasure F (t + 1) (r + 1)` is an additive
Haar measure (`rectangleMeasure_isAddHaarMeasure'`) and `Mat` is locally compact and second
countable, so `rectangleMeasure F (t + 1) (r + 1) = c • openCellHaar F r t` with
`c = addHaarScalarFactor … > 0` (`isAddLeftInvariant_eq_smul`,
`addHaarScalarFactor_pos_of_isAddHaarMeasure`); the constant of the statement is `c κ`.

`continuous_archimedeanMatrix` records that `archimedeanMatrix F r t` is continuous.

## Definition

For a finite set `S` of finite places, a function `φ` on `GL_N(𝔸)`, a complex `s` and a point
`g` of `GL_N(𝔸)`, `blockSwapArchimedeanIntegral r t S φ s g` is

```
∫ X, blockSwapSemilocalIntegral r t S φ s g (archimedeanMatrix F r t X)
  ∂archimedeanOpenCellHaar F r t,
```

the integral over the archimedean matrices of the semilocal integral at `S` based at the
adelic matrix with archimedean component `X` and component `0` at every finite place. As for
every Bochner integral in Lean, the value is `0` when the integrand is not integrable.

## The integral on the line `s λ₁`

`blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul_archimedean` has the hypotheses of
`blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul_semilocal`:

- the additive adele quotient of `F` is compact;
- cuspidal realizations `T`, `T'` of ranks `r + 1` and `t + 1` with spectral
  presentations `D`, `D'`, a spectral presentation `Dd` of `dualRealization T'`, and a
  finite set `S` of finite places containing the exceptional sets of `D`, `D'` and `Dd`;
- `IsSection T T' φ` and `IsSphericalSectionOutside T T' S φ` for a function `φ` on
  `GL_N(𝔸)`.

It concludes that there are `κ : ℝ≥0` with `κ ≠ 0` and a real `σ` such that for every complex
`s` with `σ < Re s` and every adelic point `g` of `GLG` whose matrix
`g' = adelicHomeomorph F N g` lies in `GL_N(𝒪_w)` at every finite place `w ∉ S`, if
`blockSwapTwistedKernel φ s g'` is measurable and integrable for
`rectangleMeasure F (t + 1) (r + 1)`, then

```
blockSwapStandardIntegral F r t (blockSwapSchemeSection F r t φ)
    (s • lineParameter F r t) g
  = partialBlockSwapScalar D D' hD hD' s * κ * blockSwapArchimedeanIntegral r t S φ s g'.
```

The constant `κ` depends only on `F`, `r` and `t`. `partialBlockSwapScalar D D' hD hD' s` is
the quotient of the partial pair Euler products at `s` and `s + 1` over the places outside
`S`. As in `blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul_semilocal`, the
measurability of the kernel is a hypothesis.

Proof: `blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul_semilocal` writes the left
side as the scalar times the integral of `blockSwapSemilocalIntegral r t S φ s g'` over
`integralOutside F r t ∅` for `rectangleMeasure F (t + 1) (r + 1)`. On that set the integrand equals its value at
`archimedeanMatrix F r t (archimedeanPart F r t Z)` by
`blockSwapSemilocalIntegral_eq_archimedeanMatrix` (with the first component of
`IsSphericalSectionOutside`), and the previous section turns the integral into `κ` times the
archimedean integral. The required measurability holds because
`Z ↦ blockSwapSemilocalIntegral r t S φ s g' Z` is strongly measurable
(`StronglyMeasurable.integral_prod_right'` applied to the measurable function
`(Z, X) ↦ blockSwapTwistedKernel φ s g' (localMatricesHom r t S X + Z)`) and
`archimedeanMatrix F r t` is continuous.

## Sources

The reduction of a global intertwining integral to local integrals at the finitely many
ramified places and an archimedean integral, after the unramified places contribute a quotient
of partial Euler products, follows C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de
GL(n)*, Ann. Sci. École Norm. Sup. (4) 22 (1989), §I.1 pp. 606–607 and §II.1 pp. 643–644. The
statements and proofs here are internal to the Library.
