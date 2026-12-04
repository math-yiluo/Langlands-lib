# A tame arithmetic character factors through the roots of order \(|k|-1\)

The rank-one tame inputs in Laumon (1987), (2.5.1)–(2.5.3), printed
pp. 165–167, are described by characters of the tame quotient. Over a
finite field of constants these characters have a finite inertia
level, which this file makes explicit.

## Statements

Write `G[k]` for `Gal(endGenericClosure k/endField k)`, `I[k]` for its
inertia subgroup (the fixing subgroup of `endUnramifiedField k`) and
`t[k]` for the image in `endGenericClosure k` of the uniformizer
`endUniformizer k FourierEnd.zero`, and let `tameCharacterIndex k` be
the tame index `|k| - 1`.

- `TameEndCharacterLevelStatement`: for a finite field `k`, a
  commutative group `E` and a homomorphism `χ : G[k] →* E` trivial on
  `endWildInertia k`, and for every root `ϖ` of `ϖ ^ (|k| - 1) = t[k]`
  in `endGenericClosure k`, every inertia element fixing `ϖ` lies in
  the kernel of `χ`. `tameEndCharacterLevel` proves it.
- `endRootMultiplier k ϖ hϖ : G[k] →* kˣ`: the constant unit by which
  an element multiplies `ϖ`, characterized by
  `σ ϖ = c (endRootMultiplier k ϖ hϖ σ) · ϖ` for the embedding `c` of
  `k` into the constants `endConstants k` (`endRootMultiplier_apply`). Its kernel is open
  (`isOpen_ker_endRootMultiplier`) and its restriction to inertia is
  surjective (`endInertiaRootMultiplier_surjective`).
- `exists_endTameCharacter_factor`: the restriction to inertia of a
  character trivial on wild inertia is `χ₀ ∘ endRootMultiplier` for a
  character `χ₀` of `kˣ`.
- `TameEndCharacterDecompositionStatement`: for a topological
  commutative group `E` and a continuous `χ : G[k] →* E` trivial on
  wild inertia, there are a root `ϖ` as above, a character `χ₀` of
  `kˣ` and a continuous character `ξ` of `Gal(endConstants k/k)` such
  that `χ σ = χ₀ (endRootMultiplier k ϖ hϖ σ) · ξ (constantsGalois k σ)`
  for all `σ`. `tameEndCharacterDecomposition` proves it.

## Proof

Restrict the character to completed inertia and pass to its tame
quotient. The tame quotient comparison of Laumon (2.1.1), p. 151,
identifies that quotient with the inverse limit of roots of unity of
order prime to the residue characteristic. Arithmetic Frobenius
conjugates by raising each component to the power \(|k|\).
The character is invariant under conjugation, so its values on tame
inertia are killed by exponent \(|k|-1\).

For any tame index \(n\), a compatible family \(z\) with \(z_n=1\)
has an \(n\)-th root \(w\) in the limit. Set \(w_m=z_{mn}\).
The transition laws give \(w_m^m=z_n=1\), the compatibility of the
\(w_m\), and \(w_m^n=z_m\). This proves
`TameRoots.exists_pow_eq_of_unitComponent_eq_one`. Fixing a chosen
root at \(n=|k|-1\) gives \(z_n=1\) by the root action formula and
cancellation. The character is therefore trivial on that inertia
element.

`endRootMultiplier` takes the ratio of the translated root to the
original root. This ratio has order dividing \(|k|-1\), so it satisfies
the \(|k|\)-power equation and belongs to the constant units of \(k\).
The action of inertia on the roots of the uniformizer binomial is
transitive, so every constant unit occurs.
`exists_endTameCharacter_factor` descends the inertia restriction
through this quotient to a character of \(k^\times\).

`tameEndCharacterDecomposition` extends the resulting multiplier
character to the whole arithmetic Galois group. Its kernel is open
because the multiplier is locally constant at the chosen root.
Dividing the original character by this one makes the quotient
trivial on inertia. The restriction to constants is a continuous
surjection from a compact group onto a Hausdorff group, so the
quotient character descends continuously to the Galois group of the
constants.
