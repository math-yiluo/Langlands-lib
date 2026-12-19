# No prime-to-order torsion in the component group of the fixed points: proof

`Langlands.GroupScheme.finiteOrderFixedComponent` proves
`Langlands.GroupScheme.FiniteOrderFixedComponentStatement.{u}`. Let `G` be a connected reductive
group over a field `k` of characteristic zero, and let `α` be an automorphism of `G` with
`α ^ m = 1`. Let `j : C ⟶ G` be a smooth closed subgroup representing the fixed-point functor of
`α`. Let `ℓ` be a prime coprime to `m`. Then every point `c ∈ C(k)` with `c ^ ℓ ∈ C⁰(k)` lies in
`C⁰(k)`. So the group `π₀(G^α)(k)` has no `ℓ`-torsion.

## Proof

The theorem applies the reduction
`finiteOrderFixedComponent_of_jordanComponents_of_stableTorus`
(module `Langlands.GroupScheme.FiniteOrderFixedComponentReduction`) to two proved inputs:

- `Langlands.GroupScheme.jordanComponents : JordanComponentsStatement.{u}`
  (module `Langlands.GroupScheme.JordanComponentsProof`). This is the Jordan decomposition
  `g = s u` of a point of a connected reductive group over an algebraically closed field of
  characteristic zero. The semisimple part `s` lies in the image of a torus. For every smooth
  closed subgroup `H` containing `g`, the part `s` lies in `H` and `u` lies in `H⁰`.
- `Langlands.GroupScheme.finiteOrderStableTorus : FiniteOrderStableTorusStatement.{u}`
  (module `Langlands.GroupScheme.FiniteOrderStableTorusProof`). Over an algebraically closed
  field of characteristic zero, a point `s` fixed by a finite-order automorphism `α` and lying in
  the image of a torus lies in an `α`-stable closed torus.

The reduction module explains the route. Over an algebraic closure `K` of `k`, write
`c = s u` with `J`. Then `u ∈ C⁰(K)`. The point `s` lies in an `α`-stable torus `A`. The norm
`a ↦ a · β(a) ⋯ β^{m-1}(a)` of `A` lands in the `α`-fixed points and, `A` being connected, in
`C⁰(K)`. It sends `s` to `s ^ m`. So `c ^ m ∈ C⁰(K)`. Base change of the identity component
brings this down to `c ^ m ∈ C⁰(k)`. Since `ℓ` and `m` are coprime, Bézout's identity together
with `c ^ ℓ ∈ C⁰(k)` gives `c ∈ C⁰(k)`.

The proof gives exponent `m` for `π₀(G^α)(k)`. It does not use Steinberg's theorem on fixed points
of semisimple automorphisms of simply connected groups, nor Galois cohomology.
