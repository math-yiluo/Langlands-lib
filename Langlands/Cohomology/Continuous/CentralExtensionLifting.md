# Lifting through central extensions when continuous `H²` vanishes

Module `Langlands.Cohomology.Continuous.CentralExtensionLifting`. It works with Mathlib's
continuous cohomology `continuousCohomology n X`
(`Mathlib.RepresentationTheory.Homological.ContCohomology.Basic`), the homology of the
complex of invariant continuous homogeneous cochains `homogeneousCochains X`, for the trivial
representation `X = TopRep.of (ContRepresentation.trivial k G M)` of a topological group `G` on
a topological `k`-module `M`. The group and the module lie in the same universe `Type u`, as
Mathlib's resolution requires; the coefficient ring `k` may lie in any universe.

The module supplies the cohomological input of Katz, *Local-to-global extensions of
representations of fundamental groups* (Ann. Inst. Fourier 36 (1986)), (2.3.8.1), p. 96, which
derives freeness of `G(p)` from `H²(G, 𝔽_p) = 0` through the lifting criterion (2.3.5)(3),
p. 96 (maps lift along surjections with kernel `𝔽_p`). The form proved here is: for a discrete
module `M` of trivial coefficients, if Mathlib's continuous `H²(G, M)` vanishes, every
homomorphism with open kernel from `G` to the quotient of a central extension by `M` lifts to
the extension with open kernel. Both hypotheses, discreteness of `M` and openness of the kernel,
are used; without them the conclusion can fail (for the circle group, continuous cochains to a
discrete `𝔽_p` are constant, so this `H²` vanishes, yet the identity does not lift through the
`p`-th power map of the circle). The module proves the statement directly from Mathlib's cochain
complex, through the cocycle of a set-theoretic section; it does not use any identification of
continuous cohomology with inhomogeneous cochains.

## Homology of short complexes of topological modules

`TopModuleCat.subsingleton_of_iso` transports `Subsingleton` along an isomorphism in
`TopModuleCat R`. `TopModuleCat.exists_eq_of_subsingleton_homology` says that if the homology
of a short complex `S` in `TopModuleCat R` has at most one element, every `x : S.X₂` with
`S.g x = 0` is `S.f y` for some `y`. The proof builds the left homology data whose cycles are
`TopModuleCat.ker S.g` and whose homology is the cokernel of the induced map
(`TopModuleCat.isLimitKer`, `TopModuleCat.isColimitCoker`), compares it with `S.homology` by
`homologyIso`, and reads off that the class of `x` in the quotient module vanishes.

## The differentials for trivial coefficients

In Mathlib's model the degree-`n` homogeneous cochains are nested continuous maps
`C(G, C(G, … C(G, M)))` with `n + 1` arguments, and the differential of the trivial
representation is constant-minus-composition. The map `TopRep.d X (i + 1)` restricts on
invariant cochains to the differential of `homogeneousCochains X` out of degree `i`
(`TopRep.homogeneousCochains.d_apply`). `d_one_apply`, `d_two_apply` and `d_three_apply` state
the formulas for `d X 1`, `d X 2` and `d X 3`, that is, for the differentials out of degrees
0, 1 and 2:

- `(d X 1) f x y = f y - f x`,
- `(d X 2) F x y z = F y z - F x z + F x y`,
- `(d X 3) T w x y z = T x y z - T w y z + T w x z - T w x y`.

All three hold by unfolding the definitions (`rfl` up to `abel`).

## Continuous 2-cocycles are coboundaries

`exists_coboundary_of_subsingleton_two`: if `continuousCohomology 2 X` is a subsingleton and
`c : C(G × G, M)` satisfies the inhomogeneous cocycle identity

`c (h, l) - c (g * h, l) + c (g, h * l) - c (g, h) = 0`  for all `g h l`,

then there is `f : C(G, M)` with `c (g, h) = f h - f (g * h) + f g` for all `g h`.

Proof. The homogeneous cochain `T x y z = c (x⁻¹ * y, y⁻¹ * z)` is a continuous nested map
(two curryings of a continuous map on `(G × G) × G`) and is invariant under the diagonal
action, so it lies in degree 2 of `homogeneousCochains X`; `d_three_apply` and the cocycle
identity at `(w⁻¹ * x, x⁻¹ * y, y⁻¹ * z)` show that its differential vanishes. Since
`homologyIsoSc'` identifies the degree-2 homology with the homology of the short complex
`sc' 1 2 3`, the previous section gives an invariant `F` of degree 1 with `(d X 2) F = T`. Put
`f h = F 1 h`. Invariance gives `F g (g * h) = F 1 h`, and evaluating `(d X 2) F = T` at
`(1, g, g * h)` gives `c (g, h) = f h - f (g * h) + f g`.

## Lifting through central extensions

`exists_lift_of_subsingleton_two`: assume `M` is discrete and `continuousCohomology 2 X` is a
subsingleton. Let `β : E →* A` be a surjective homomorphism of groups and
`ι : Multiplicative M →* E` an injective homomorphism with range `β.ker`, central in `E`
(`ι z * e = e * ι z`). Then every homomorphism `ψ : G →* A` with open kernel has a lift
`ψ' : G →* E` with open kernel and `β (ψ' g) = ψ g` for all `g`.

Proof. Choose a set-theoretic section `s` of `β`. Then `s a * s b = ι (κ a b) * s (a * b)`
for a unique `κ a b : M`, and associativity in `E`, centrality and injectivity of `ι` give the
cocycle identity for `κ`. The map `c (g, h) = κ (ψ g) (ψ h)` is locally constant, hence
continuous (a homomorphism with open kernel is locally constant,
`Langlands.ProP.isLocallyConstant_of_isOpen_ker` in `Langlands.GroupTheory.ProPCharacters`), and
is a 2-cocycle on `G`; the previous theorem writes it as
`c (g, h) = f h - f (g * h) + f g` with `f` continuous. The map
`ψ' g = ι (-f g) * s (ψ g)` is multiplicative by this identity and centrality, satisfies
`β ∘ ψ' = ψ` because `ι` lands in `β.ker`, and is locally constant (`f` is continuous into a
discrete space and `ψ` is locally constant), so its kernel, the fibre over `1`, is open.
