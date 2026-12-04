# Automorphic functions on the group scheme are automorphic forms on `GG`

Let `D : CentralSimpleUnitaryData E K A n` be the central simple algebra
data of `Langlands.Shimura.Unitary.CMData`, `C` Harris signature charts for
it, and `GG` the similitude group of the involution `D.rationalInvolution` of
the `ℚ`-algebra `A`. The Library has two models of automorphic forms on `GG`:

* the group-scheme model of `Langlands.Automorphic.GroupSchemeInvariantForms`,
  for functions on the adelic points
  `AdelicGroupPoints ℚ D.rationalGroupScheme` of the group scheme
  (`IsLeftInvariantUnder`, `IsAdelicSmoothFunction`,
  `IsInfiniteSubgroupFiniteFunction`, `IsCenterFiniteFunction`,
  `IsAutomorphicFunctionOn`, following Mœglin–Waldspurger I.2.5 and I.2.17);
* the concrete model `D.automorphicForms C`
  (`Langlands.Shimura.Unitary.SimilitudeAutomorphicForms`) of functions on
  `D.AdelicPoints = GG(ℝ) × GG(𝔸_f)`. By `mem_automorphicForms_iff`, such a
  function `f` lies in it exactly when it is smooth in the archimedean
  variable, (a) `f(γ p) = f(p)` for `γ ∈ GG(ℚ)`, (b) `f` is right invariant
  under a compact open subgroup of `GG(𝔸_f)`, (c) `f` is right finite under
  Kottwitz's `K_∞ = D.archimedeanCentralizer C`, and (d) `f` is
  `Z(𝔤_ℂ)`-finite.

This module compares them. It transports functions along the isomorphism of
topological groups `D.adelicPointsContinuousEquiv : GG(𝔸) ≅ GG(ℝ) × GG(𝔸_f)`
(`Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints`). It shows that a
function on the group-scheme points that is left invariant under `A_G GG(ℚ)`,
smooth, finite under the compact part of `K_∞` and `𝔷`-finite transports to
an element of `D.automorphicForms C`.

The finiteness conditions differ between the two models. The group-scheme
model asks for finiteness under a compact subgroup, here the compact part
`D.archimedeanCompact C` (the elements of `K_∞` with multiplier one,
`Langlands.Shimura.Unitary.SimilitudeArchimedeanMaximalCompact`). The concrete
model asks for finiteness under all of `K_∞`, which is not compact, since it
contains the real scalars. The two conditions are bridged by left invariance
under `A_G`, the group of positive real points of the split centre.

## Statements

Throughout, `φ` is a complex function on `AdelicGroupPoints ℚ D.rationalGroupScheme`.

* `D.adelicFunctionEquiv`: the `ℂ`-linear equivalence
  `(GG(𝔸) → ℂ) ≃ (D.AdelicPoints → ℂ)`, `φ ↦ φ ∘ D.adelicPointsContinuousEquiv⁻¹`.
  The lemmas `adelicFunctionEquiv_apply` and `adelicFunctionEquiv_comp`
  unfold it.
* `adelicPointsContinuousEquiv_symm_mk`,
  `adelicPointsContinuousEquiv_symm_mul_ofInfinite` and
  `adelicPointsContinuousEquiv_symm_mul_ofFinite`: the inverse comparison
  sends `(x, y)` to the adelic point with infinite and finite components
  the transports of `x` and `y`. Right multiplication by an infinite (finite)
  adelic point `x` (`l`) corresponds to right multiplication of the first
  (second) coordinate by its transport.
* `adelicFunctionEquiv_slice`: for `y ∈ GG(𝔸_f)`, the archimedean slice
  `a ↦ (adelicFunctionEquiv φ)(a, y)`, read on the infinite adelic points,
  is the infinite slice `functionInfiniteSlice ℚ _ φ b` at the transport `b`
  of `y`.
* `adelicFunctionEquiv_mem_smoothFunctions`: if every infinite slice of `φ`
  lies in `InfinitePlotSmoothFunctions`, then `adelicFunctionEquiv φ` lies in
  `D.smoothFunctions`.
* `realScalar_mem_archimedeanCentralizer`: for real `t ≠ 0`, the scalar
  similitude `D.realScalar t ht = (t, t²)` lies in `K_∞`.
* `realScalar_inv_mul_realScalar`: `realScalar t⁻¹ * realScalar t = 1`.
* `exists_archimedeanCompact_mul_realScalar`: assume Harris's rank
  alternative `3 ≤ n ∨ ∃ i, i ≠ C.distinguished`. Every `k ∈ K_∞` is a
  product `k₀ · realScalar t` with `k₀ ∈ D.archimedeanCompact C` and real
  `t > 0`.
* `realTranslation_eq_of_archimedeanCentralizer`: assume `D.IsDivision`. If
  `φ` is left invariant under `canonicalRationalSubgroup ℚ D.rationalGroupScheme`
  (the subgroup `A_G GG(ℚ)`) and `ψ = adelicFunctionEquiv φ` is smooth, then
  for `k₀ ∈ GG(ℝ)` and real `t > 0` the right translates of `ψ` by
  `k₀ · realScalar t` and by `k₀` agree.
* `isFiniteVector_archimedeanTranslation`: assume `D.IsDivision` and the rank
  alternative. If `φ` is left invariant under `A_G GG(ℚ)`, satisfies
  `IsInfiniteSubgroupFiniteFunction` for `D.infiniteArchimedeanCompact C`
  (the compact part of `K_∞` on the infinite adelic points), and
  `ψ = adelicFunctionEquiv φ` is smooth, then `ψ` is a finite vector of the
  right translation action `D.archimedeanTranslation C` of `K_∞`.
* `adelicFunctionEquiv_mem_automorphicForms` (main theorem): assume
  `D.IsDivision`, the rank alternative, a smoothness datum
  `hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom` and
  `hcalc : AdelicDifferentialCommutator ℚ D.rationalGroupScheme hsmooth`. If
  `φ` is left invariant under `A_G GG(ℚ)`, satisfies `IsAdelicSmoothFunction`,
  `IsInfiniteSubgroupFiniteFunction` for `D.infiniteArchimedeanCompact C`, and
  `IsCenterFiniteFunction` for `hsmooth, hcalc`, then
  `adelicFunctionEquiv φ ∈ D.automorphicForms C`.
* `adelicFunctionEquiv_mem_automorphicForms_of_isAutomorphicFunctionOn`: the
  same conclusion for `φ` satisfying
  `IsAutomorphicFunctionOn ℚ _ hsmooth hcalc (rationalSubgroup ℚ _)
  (D.infiniteArchimedeanCompact C) rho φ` (an automorphic function on
  `GG(ℚ) \ GG(𝔸)` for a matrix representation `rho`) that is also left
  invariant under `A_G GG(ℚ)`. The moderate growth condition of
  `IsAutomorphicFunctionOn` is not used: `D.automorphicForms C` imposes no
  growth condition.

## Proof

The comparison lemmas for the inverse equivalence are obtained by applying
the injective map `D.adelicPointsContinuousEquiv` and using its values on
pairs, on infinite and finite adelic points and on rational points
(`adelicPointsContinuousEquiv_pair`, `_ofInfinite`, `_ofFinite`,
`_rational`). Smoothness follows from the slice identity and
`D.isSmoothReal_of_isPlotSmooth`
(`Langlands.Shimura.Unitary.SimilitudePlotSmooth`), which turns a plot-smooth
function on `GG(ℝ)` into a smooth one.

**Decomposition of `K_∞`.** Real scalars commute with every similitude
(`scalarSimilitude_commute`), so they lie in the centralizer `K_∞`. For
`k ∈ K_∞` the real multiplier `m` of `k` is positive under the rank
alternative (`D.realMultiplier_positive`,
`Langlands.Shimura.Unitary.HarrisRealMultiplierPositive`). Put `t = √m`. The
element `k₀ = k · realScalar t⁻¹` lies in `K_∞`, and its multiplier is
`m · t⁻² = 1`, so `k₀` lies in the compact part. Then
`k = k₀ · realScalar t`.

**Scalars act trivially.** Under `D.IsDivision`, the module
`Langlands.Shimura.Unitary.SimilitudeScalarSplitCentre` shows
(`apply_mul_realScalar_eq_of_isLeftInvariantUnder`) that a function whose
pullback is left invariant under `A_G GG(ℚ)` is right invariant under the
positive real scalars. The pullback of `adelicFunctionEquiv φ` is `φ`.
Applied at the point `(p₁ k₀, p₂)`, this gives
`ψ(p₁ k₀ realScalar t, p₂) = ψ(p₁ k₀, p₂)`.

**`K_∞`-finiteness.** Let `S` be the span of the right translates of `φ` by
the compact part on the infinite adelic points. It is finite dimensional by
hypothesis. By the decomposition of `K_∞` and the previous step, each right
`K_∞`-translate of `ψ` is a right translate by an element `k₀` of the compact
part. That translate is the transport of the right translate of `φ` by the
corresponding infinite adelic point. So the image in `D.AdelicPoints → ℂ` of
the orbit span of `ψ` lies in the image of `S` under `adelicFunctionEquiv`,
and is finite dimensional. The orbit span itself is isomorphic to this image,
because the inclusion of `D.smoothFunctions` is injective.

**The main theorem.** Condition (c) is the previous step. The other
conditions are checked as follows.

* (a) A rational point `γ ∈ GG(ℚ)` acts on `D.AdelicPoints` through
  `D.rationalDiagonal γ`. Its transport to `GG(𝔸)` is the image of the
  corresponding rational point of the group scheme
  (`D.rationalPointsEquiv`), so it lies in `canonicalRationalSubgroup`.
* (b) The smoothness hypothesis gives an open subgroup `L` of the finite
  adelic points of the group scheme fixing `φ`. Its preimage `U` in `GG(𝔸_f)`
  is a neighbourhood of `1`. Since `GG(𝔸_f)` is locally profinite
  (`isLocallyProfinite_finiteAdelicPoints`), van Dantzig's theorem gives a
  compact open subgroup inside `U`, and that subgroup fixes
  `adelicFunctionEquiv φ`.
* (d) `D.isCenterFinite_iff_adelicSlice`
  (`Langlands.Shimura.Unitary.SimilitudeAdelicEnveloping`) reduces
  `Z(𝔤_ℂ)`-finiteness to the annihilation of all adelic slices by one ideal
  of finite codimension of `AdelicEnvelopingCenter`. By the slice identity
  these slices are the infinite slices of `φ`, which the ideal from
  `IsCenterFiniteFunction` annihilates.

## Provenance

The module is derived. Both models follow the standard definition of
automorphic forms (Borel–Jacquet, *Automorphic forms and automorphic
representations*, §4; Mœglin–Waldspurger, *Spectral decomposition and
Eisenstein series*, I.2). The comparison is the routine check that the two
Library formulations agree on `GG`, together with the decomposition of
Kottwitz's `K_∞` as its compact part times the positive real scalars.
