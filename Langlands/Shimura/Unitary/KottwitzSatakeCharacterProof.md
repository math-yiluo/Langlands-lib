# Realization of chart Hecke characters by unramified principal series

`sphericalHeckeCharacterRealization` proves
`SphericalHeckeCharacterRealizationStatement` for a chart `c` of rank `n > 0` at a finite
place `p` of `ℚ` unramified in `K`. For an algebraically closed field `Ω` of characteristic
zero, every `Ω`-algebra character `ω` of the Hecke algebra of `c.level` occurs on a nonzero
level-fixed vector of the unnormalized principal series. The inducing torus character is
trivial on the torus points of the level.

The Iwasawa decomposition defines an additive valuation `ν` on the local group. It is
right invariant under the level and is additive along left multiplication by the Borel
subgroup. Its Satake transform `S` sums `a(xK_p) [ν(x)]` over the left cosets `xK_p` in
`G/K_p` on which the Hecke function `a` is nonzero. The Cartan decomposition and
principal-minor bounds give injectivity of `S` via `CartanDatum.satake_injective`.
`chartSatake_finite` gives module finiteness of the cocharacter group algebra over the
image of `S`. Thus the extension is integral. Transport `ω` to the image and apply
`exists_algHom_extend` to obtain a character `χ` of the group algebra with `χ ∘ S = ω`.

The value of `χ` on a monomial is a unit since the monomial is invertible. Compose this
character on cocharacters with `torusVal` to obtain `ξ`. The valuation vanishes on the
torus points of the level, so `ξ` is unramified. The function `g ↦ χ([ν(g)])` has the
required Borel covariance and right invariance by the two valuation rules. The level is
open by `chartLevel_isOpen`, and `Induction.smoothFunctionOf` constructs the smooth
principal-series vector. It is fixed by the level and takes value `1` at the identity.

The Hecke action is a finite sum of right translations. Evaluating it at each group
element and applying `IwasawaValuation.sum_eval_mul_out` gives the original vector
multiplied by `χ(S a) = ω(a)` for every Hecke element `a`.

The source is Cartier, *Representations of p-adic groups: a survey*, Corvallis I (1979),
§4.2, Theorem 4.1 and Corollary 4.2 (printed pp. 147–149), and §4.3 (printed p. 150),
source `cartier-1979-representations-padic-groups`. The Lean proof uses the unnormalized
transform and derives the integral extension by direct module finiteness from its
support bounds.
