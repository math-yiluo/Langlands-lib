# Parameter restriction to an intrinsic nested parabolic

Let `t : NestedLeviParabolic fam J₁ J` be the nested Levi parabolic data of two
standard indices `J₁ ≤ J`: a parabolic `t.P` of the Levi `M_J`, its embedding
`t.ambientParabolicHom : t.P ⟶ P_{J₁}` into the smaller ambient parabolic, the
inclusion `t.inclusion : P_{J₁} ⟶ P_J` and the Levi retraction
`t.projection : P_J ⟶ M_J`.

This file contains no Prop-valued statement definition. It defines one
homomorphism and proves four theorems.

- `innerParabolicProjection : P_{J₁} ⟶ t.P` is the restriction of the Levi
  retraction of `P_J` to `P_{J₁}`. Its image lies in `t.P` because `t.P` is the
  pullback of the smaller parabolic to the Levi. It satisfies
  `innerParabolicProjection ≫ t.p = t.inclusion ≫ t.projection`
  (`innerParabolicProjection_comp`).
- `ambientParabolicHom_comp_innerParabolicProjection`: the embedding followed by
  this projection is the identity of `t.P`.
- `parameterRestrict_ambientParabolicHom_surjective`: restriction of complex
  character parameters from `P_{J₁}` to `t.P` along the embedding is surjective.
  Restriction of parameters reverses composition, so restriction along the
  projection is a right inverse.
- `ambientParabolicHom_imaginaryParameter`: this restriction sends the imaginary
  parameter of a real parameter `x` to the imaginary parameter of the real
  restriction of `x`.

## Source

In P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
109107, (4.1), §4.1, p. 16, the relative Eisenstein series `E^Q_P(·, φ, λ)` is
characterized by the Eisenstein series of `P ∩ M_Q` in `M_Q` at the same parameter
`λ`. The source identifies the parameter spaces of `P` and of `P ∩ M_Q` tacitly;
the theorems here supply that identification as a split surjection of character
parameters compatible with imaginary parameters.
