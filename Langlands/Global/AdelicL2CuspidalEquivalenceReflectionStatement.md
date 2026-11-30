# Unitary equivalence of irreducible cuspidal subspaces with isomorphic finite vectors

`Langlands.Global.AdelicL2CuspidalEquivalenceReflectionStatement` concerns a connected
reductive group `G` over a number field `F`, the canonical quotient `[G]` with its
canonical measure, and two irreducible closed invariant subspaces `V₁`, `V₂` of `L²([G])`
contained in the cuspidal subspace `canonicalFullAEL2CuspidalSubmodule`. It says that if
the finite vectors of `V₁` and of `V₂` are isomorphic as `(𝔤, K_∞) × G(𝔸_f)`-modules,
then `V₁` and `V₂` are unitarily equivalent representations of `G(𝔸_F)`.

## Hypotheses

The hypotheses on `G`, `rho`, `hPD`, `K` and on each of `V₁`, `V₂` are those of
`Langlands.Global.AdelicL2CuspidalAlgebraicIrreducibilityStatement`:

- `G` is an affine group scheme of finite type over `Spec F`, connected reductive
  (`hG`), with structure morphism smooth of relative dimension `d` (`hsmooth`).
- `rho : MatrixRepresentation G (Fin N)` is a homomorphism of group schemes from `G` to
  `GL_N` with `0 < N`, and `IsClosedSubgroup rho` says that its underlying morphism of
  schemes is a closed immersion.
- `hPD : ParabolicDynamicStatement` is the explicit argument used by
  `canonicalFullAEL2CuspidalSubmodule` in the construction of the cuspidal subspace; the
  Library theorem `Langlands.GroupScheme.parabolicDynamic` proves it.
- `K` is a maximal compact subgroup of `G(𝔸_F)`
  (`AdelicGroupPoints.IsMaximalCompactSubgroup`), and `K_∞` is its archimedean part, the
  preimage of `K` under the inclusion `ofInfinite` of `G(F_∞)` into `G(𝔸_F)`.
- `V₁` and `V₂` are irreducible closed invariant subspaces
  (`Langlands.Analysis.IsIrreducibleSubrepresentation`) for the right regular
  representation `canonicalL2RightAction` of `G(𝔸_F)` on `L²([G])`, both contained in
  `canonicalFullAEL2CuspidalSubmodule`. `R` is the same representation by bounded
  operators (`canonicalL2BoundedRightAction`), and `π` its restriction to `G(F_∞)` along
  `ofInfinite`.

As in the irreducibility statement, `smoothChartedSpace F G hsmooth` makes `G(F_∞)` a
charted space modelled on the real vector space `smoothModel F d`, `I = 𝓘(ℝ, smoothModel F d)`,
and for `X` in `smoothModel F d`, the tangent space at the identity, `lieDerivative I π X x`
is the derivative at the identity, in the direction `X`, of the orbit map `g ↦ π g x`
(with Mathlib's convention that `mfderiv` is zero where the map is not differentiable).
The embedding `rho` and the integer `N` do not occur in the conclusion.

The finite vectors of `Vᵢ` form the space `Vᵢ ⊓ canonicalL2FiniteSubmodule hG K`: vectors
of `Vᵢ` whose `K_∞`-translates span a finite-dimensional space and which are fixed by some
open subgroup of `G(𝔸_f)`. The isomorphism of finite vectors is a complex linear
equivalence `T` from the finite vectors of `V₁` to those of `V₂` with three intertwining
properties. Each is written for a pair `x`, `x'` of finite vectors of `V₁` with `x'` equal
to the image of `x`, because the operators act on all of `L²([G])` and `T` is defined only
on finite vectors:

- for `k` in `K_∞`, if `x' = R(k) x` then `T x' = R(k) (T x)`;
- for `l` in `G(𝔸_f)`, acting through `ofFinite`, if `x' = R(l) x` then
  `T x' = R(l) (T x)`;
- for `X` in `smoothModel F d`, if `x' = lieDerivative I π X x` then
  `T x' = lieDerivative I π X (T x)`.

## Conclusion

There is a linear isometric equivalence `U : V₁ ≃ₗᵢ[ℂ] V₂` intertwining the right
translations: for every `a` in `G(𝔸_F)` and `x`, `x'` in `V₁` with `x' = R(a) x`, one has
`U x' = R(a) (U x)`.

## Source

Getz and Hahn, *An Introduction to Automorphic Representations* (2024), Theorem 6.6.2,
last assertion, printed p. 171 (PDF p. 185): if `(π₁, V₁)` and `(π₂, V₂)` are irreducible
unitary representations of `G(𝔸_F)` and `V₁fin` is isomorphic to `V₂fin`, as
`(𝔤, K_∞) × G(𝔸_f)`-modules in the number field case, then `(π₁, V₁)` and `(π₂, V₂)` are
unitarily equivalent. Here `V_fin` is the space of `K`-finite vectors of (6.24), printed
p. 170 (PDF p. 184), for `K = K_∞ K^∞` with `K^∞` compact open in `G(𝔸_f)`. The statement
here is this assertion for two irreducible closed invariant subspaces of the cuspidal part
of `L²([G])`, with the finite vectors of `canonicalL2FiniteSubmodule` as `V_fin`; a vector
is `K^∞`-finite exactly when an open subgroup of `G(𝔸_f)` fixes it. Intertwining the real
Lie derivatives is the same as intertwining the complexified Lie algebra `𝔤`, because `T`
is complex linear.

Getz and Hahn derive the assertion from their Theorem 4.4.10, printed p. 119 (PDF p. 134),
quoted from Wallach, *Real Reductive Groups I*, Theorem 3.4.11, together with their
Proposition 5.3.8 and Theorem 6.6.1.

Registered source `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
