# Quotient equivariance descended through a kernel reflection

`MoyPrasadHom.Commutes.of_lifted_square_of_kernel` descends a
commutative square of Moy–Prasad homomorphisms through compatible
maps `ι` of points and `ιL` of tangent vectors. The data are two
downstairs comparisons `φ`, `φ'` and two upstairs comparisons `ψ`,
`ψ'`, with downstairs maps `f`, `d` and upstairs maps `f₁`, `d₁`
satisfying `ι ∘ f = f₁ ∘ ι` and `ιL ∘ d = d₁ ∘ ιL`. The lemma assumes:

- `ι` and `ιL` carry the domains and numerator lattices of `φ` and
  `φ'` into those of `ψ` and `ψ'`;
- the squares `(ι, ιL)` from `φ` to `ψ` and from `φ'` to `ψ'`, and
  the upstairs square `(f₁, d₁)` from `ψ` to `ψ'`, commute;
- `φ'` is surjective;
- an element `h` of the domain of `φ'` with `ψ'(ι h) = 1` satisfies
  `φ' h = 1`.

The conclusion is that the square `(f, d)` from `φ` to `φ'` commutes.

The sibling lemma `MoyPrasadHom.Commutes.of_lifted_square` (module
`TameDescent.ComparisonDescent`) assumes instead that the target
denominator Lie lattice is reflected by `ιL`. The present lemma
replaces that Lie-lattice reflection by surjectivity of `φ'` and a
reflection of its kernel, a condition on group elements.

## Proof

Let `g ↦ g' = f g` and `X ↦ Y = d X` with `φ g = [X]`. Choose a
representative `Z` of `φ' g'`. The upstairs square gives
`ψ'(ι g') = [ιL Y]`, and the square from `φ'` to `ψ'` gives
`ψ'(ι g') = [ιL Z]`. Hence `ιL (Z - Y)` lies in the upstairs
denominator. By surjectivity, `φ' h = [Z - Y]` for some `h`. The
square from `φ'` to `ψ'` gives `ψ'(ι h) = [ιL (Z - Y)] = 0`, so
`φ' h = 1` by the kernel hypothesis. Thus `Z - Y` lies in the
downstairs denominator, and `φ' g' = [Z] = [Y]`.

## Closed statement

`LiftedSquareKernelDescentStatement` states the lemma for arbitrary
groups `Γ`, `Γ₁` in universe `u`, additive groups `V`, `V₁` in universe
`v`, and arbitrary homomorphisms. `liftedSquareKernelDescent` proves
it from the lemma.

## Use and source

In Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Theorem 13.5.1 compares depth subgroup quotients with Lie lattice
quotients. The lemma is the formal step that carries equivariance of
such a comparison down from a tamely ramified scalar extension. In
that use, the kernel hypothesis combines three facts: the kernel of
the upstairs comparison is its denominator depth subgroup; scalar
extension reflects that subgroup into the downstairs denominator
depth subgroup; and that subgroup lies in the kernel of `φ'`. The
lemma itself is elementary group theory and is not in the book. The
registered source is `kaletha-prasad-2023-bruhat-tits-new-approach`
with SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
