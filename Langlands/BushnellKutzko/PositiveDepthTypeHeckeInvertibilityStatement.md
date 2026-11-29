# Invertibility of the Hecke kernels of a simple type of kind (a) on one double coset

The module `Langlands.BushnellKutzko.PositiveDepthTypeHeckeInvertibilityStatement` states
that, for a simple type of kind (a), the Hecke kernel attached to an element `x ∈ B_β^×` and a
nonzero intertwiner `Θ ∈ I_x(ρ)` is invertible under coset convolution. The kernels, the
convolution and the unit are those of `Langlands.Representation.Hecke.CosetKernel`.

Source: C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups* (1993), `bushnell-kutzko-1993-admissible-dual-gln` (SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`; PDF page = printed page
+ 12): Main Theorem (5.6.6), printed p. 190, with (5.4.6)(ii) and (5.4.8)–(5.4.9),
printed pp. 179–180, (5.5.11), printed p. 185, (5.5.17), printed p. 187, and the Hecke
algebra formalism of §4.1, printed pp. 143–144, including Proposition (4.1.1).

## `PositiveDepthTypeHeckeInvertibilityStatement`

Take a nonarchimedean local field `F`, `n > 0` and `ψF : AddChar F ℂ`. Take a subgroup `J` of
`GL_n(F)` and a smooth representation `ρ` of `J`, exhibited as a simple type of kind (a) by
`IsSimpleTypeData ψF S q e (glRepresentationToAut ρ)` (BK93 (5.5.10)(a)). Take an element
`x ∈ GL_n(F)` whose image under `Matrix.GeneralLinearGroup.toLin` lies in
`B_β^× = centralizerUnitGroup S.b`, and a nonzero `Θ ∈ intertwiningSpace ρ ρ x`. Then there is
`p : GL_n(F) → End_ℂ(W)` (`W` the carrier of `ρ`) such that

- `IsHeckeKernel ρ p` and `IsCosetFinite J p` hold;
- `conv J (cosetKernel ρ x Θ) p = unit ρ`;
- `conv J p (cosetKernel ρ x Θ) = unit ρ`.

Here `cosetKernel ρ x Θ` is zero off `J x⁻¹ J` and takes the value `ρ(a) ∘ Θ ∘ ρ(b)` at
`a x⁻¹ b` (`a, b ∈ J`). The universes of the field and of the carrier of `ρ` are
independent.

## Relation to the source

`GLSimpleTypeData.isCompact_isOpen`, applied to `GLSimpleTypeData.positiveDepth`, gives compactness
and openness of `J` in `GL_n(F)`. The pair isomorphism in `IsSimpleTypeData` identifies the
carrier of `ρ` with a tensor product of finite-dimensional complex spaces. Normalize the Haar
measure of `GL_n(F)` so that `J` has volume one.

- `IsHeckeKernel ρ f` is the condition `f(k₁ g k₂) = ρ(k₁) ∘ f(g) ∘ ρ(k₂)` for
  `k₁, k₂ ∈ J`. The support and its inverse are unions of left `J`-cosets, which are
  compact and open. Thus `IsCosetFinite J f` amounts to compact support. Together these
  predicates describe the `End_ℂ(W)`-valued algebra BK93 calls `H(G, ρ̌)` on printed p. 143.
- `conv J` is BK93's convolution `Φ₁ * Φ₂(g) = ∫_G Φ₁(y) ∘ Φ₂(y⁻¹ g) dy` on these
  functions, since the integrand is constant on each left coset of volume one. `unit ρ`
  is its unit element `e` (printed p. 143).
- By the proof of (4.1.1), printed p. 144, at the element `x⁻¹`, `cosetKernel ρ x Θ` is the
  element of `H(G, ρ̌)` supported on `J x⁻¹ J` that corresponds to `Θ`.

BK93 (5.6.6) gives an algebra isomorphism `Ψ : H(e, q_E^f) → H(G, λ)` for a simple type
`(J, λ)` of kind (a) with centralizer order `𝔅` of period `e`. For `w` in the group `W̃(𝔅)` of
(5.5.9), `Ψ[w]` has support `JwJ`. The double cosets `JwJ` for distinct `w` are distinct
(5.5.17). By (5.5.11), every element intertwining `λ` lies in `J W̃(𝔅) J`. Since the `Ψ[w]`
form a basis with disjoint supports, only the coefficient of `Ψ[w]` can be nonzero in a
function supported on `JwJ`. In the affine Hecke algebra the simple generators are invertible
by the quadratic relation (5.4.6)(ii), since `q_E^f ≠ 0`. The length-zero generator is
invertible by (5.4.6)(i), and the expression (5.4.9) for the basis (5.4.8) gives invertibility
of every `[w]`. Hence every nonzero function supported on a single double coset is invertible.

The map `F ↦ F̌`, `F̌(g) = F(g⁻¹)^∨` (transpose), is an anti-isomorphism
`H(G, ρ̌) → H(G, ρ)` (printed p. 143), and it carries invertibility from one algebra to the
other. `cosetKernel ρ x Θ` corresponds to the function `F̌` of `H(G, ρ)` supported on `JxJ`
with value `Θ^∨ ≠ 0` at `x`. So its invertibility in `H(G, ρ̌)` is the statement above for
that function. The proposition records it for the elements `x ∈ B_β^×` used in
`PositiveDepthTypeHeckeInjectivityStatement`.

The module states the proposition and does not prove it.
