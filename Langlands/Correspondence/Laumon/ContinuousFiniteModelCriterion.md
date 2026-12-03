# A continuity criterion for rational stalks

The module proves `isContinuousFiniteModelStalk_of_semilinear`. The input is a
module `M` over `Γ ℚ̲̄_ℓ` with a family of endomorphisms satisfying the action
laws of a compact topological group `G`. A finitely generated module `M₀`
over `R₀` has an additive semilinear map `φ` to `M`. The scalar map has values
in the constants of norm at most one, the image of `φ` spans `M`, and `φ`
intertwines the actions. For each `x, w ∈ M₀` and each `m`, the set of
`g` with `ρ₀(g)x - w ∈ ℓᵐ M₀` is open.

Restrict scalars on `M` along `Profinite.PadicAlgCl.constRingHom`. The images
of a finite generating set of `M₀` span over `ℚ̄_ℓ` by semilinearity and the
surjectivity of the constant sections map. The endomorphisms give a
finite-dimensional representation on this carrier by the action laws.

For continuity use `isLadicContinuous_iff`, which tests every linear
functional on each orbit map. After composing with `φ`, a linear functional
has bounded norm on `M₀`. The sum of the norms on the chosen generators
is a bound by the ultrametric inequality and the bound on coefficient norms.
At `g₀`, the open set on which `ρ₀(g)x - ρ₀(g₀)x` is a multiple of `ℓᵐ`
therefore bounds the variation in the functional on the orbit of `φ x`
by that bound times `‖ℓ‖ᵐ`. These tests are continuous on a subspace, which
is all of `M` by spanning. `IsLadicContinuous.isLadicDefinedOverFiniteExtension`
then gives definability over a finite extension, using compactness of `G`.
The additive equivalence with the original module is the identity on the carrier.

The criterion for two consecutive scalar changes composes the two additive
maps. The open-set lemmas use a reduction map with kernel the integer
multiples of `N`. By equivariance, the congruence with `w` is equivalent to
an equality of images in the reduced module. The open orbit fibre pulls back
to the desired open set. The prime-power form uses `N = ℓᵐ`, and
`exists_norm_le_one_Γ_map_rationalization` supplies the scalar bound for
`Γ 𝒪̲_L ⟶ Γ L̲ ⟶ Γ ℚ̲̄_ℓ` by writing each integral section as a constant.
