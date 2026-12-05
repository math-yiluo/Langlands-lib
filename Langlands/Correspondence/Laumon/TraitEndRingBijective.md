# Compatible extensions of an automorphism of the end trait are bijective

Fix an automorphism `ν` of the end ring `endRing k` that fixes the constants
`k`. The end field `endField k` is the separable closure of `k(t)` in `k((t))`,
and `endRing k` consists of its elements that are power series. Fix also an
automorphism `νF` of the end field extending `ν`. Let `νs`, `νK`, `νΩ`, `τ` be ring endomorphisms of the following rings:

- the strict ring `endStrictRing k`,
- the maximal unramified subextension `endUnramifiedField k`,
- the separable generic closure `endGenericClosure k`,
- the strict residue ring `strictResidueRing k`.

Assume they are compatible with `ν`, `νF` and with each other through the
structure maps. These are the hypotheses `hs`, `hK`, `hΩ`, `hτ` and `hF` of
`LocalFourierReflectionStatement`. This file proves that the four maps are
bijective. These maps are the lift data of `ν` in the Library's statement of
the compatibility of the local Fourier transforms with simultaneous negation of
both coordinates: its extensions to the strict henselization, to its fraction
field, to the separable closure and to the strict residue ring.

- `bijective_genericClosure_of_compatible`: `νΩ` is semilinear for `νF` over
  the end field (`genericClosure_comp_algebraMap`). The separable generic
  closure is separably closed and separable over the end field, so
  `Langlands.FieldTheory.bijective_of_comp_algebraMap` applies.
- `bijective_unramified_of_compatible`: `νK` is injective. For surjectivity,
  take the inverse `μ` of `νΩ`. It fixes the constants `k`
  (`genericClosure_fixes_constants`), so it preserves `endConstants k`
  (`map_mem_endConstants`). This is the relative algebraic closure of `k` in
  the separable generic closure, consisting of its elements integral over `k`;
  a ring endomorphism fixing `k` is a `k`-algebra map, and such maps preserve
  integrality over `k`. The map `μ` is also semilinear for `νF⁻¹`, so it
  preserves the end field. Hence it preserves the subextension
  `endUnramifiedField k` that they generate (`map_mem_endUnramifiedField`). For
  `z` in this subextension, `μ z` is a preimage of `z` under `νK`.
- `bijective_strict_of_compatible`: `νs` is the restriction of `νK` to the
  integral closure of the end ring. Injectivity follows from that of `νK`. A
  preimage under `νK` of an integral element is integral, because `νK` is
  bijective (by the previous item) and semilinear for the automorphism `ν`
  (`unramified_comp_algebraMap`). The lemma `mem_endStrictRing_of_map` states
  this for any bijective ring endomorphism of the maximal unramified
  subextension that is semilinear for `ν`.
- `bijective_residue_of_compatible`: this uses `ν t = −t` for the uniformizer
  `t`. Then `νs` sends the strict uniformizer to its negative. The strict
  residue ring is the quotient by the ideal it generates, and `νs` is bijective,
  so `νs` maps this ideal onto itself. Hence `τ` is injective. Surjectivity
  follows from that of `νs` and of the quotient map.
