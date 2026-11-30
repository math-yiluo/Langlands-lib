# Root forms for intrinsic relative regularity

Let `fam` be a standard parabolic family of `G` with maximal split torus `T`,
`I ≤ J` standard indices and `t : NestedLeviParabolic fam I J`. The Levi `M_J`
carries the intrinsic standard family, with the same torus `T`, in which `I`
defines a standard parabolic `P'`; `b : P' ⟶ P_I` is the embedding
`ambientParabolicHom` of the intrinsic presentation. Each standard family has its
Weyl-invariant form `torusForm` on the real character space of `T`.

This file contains no Prop-valued statement definition. It proves three theorems.

- `torusRestrictReal_ambientParabolicHom`: for a real parameter `x` of `P_I`, the
  restriction of `x` to `P'` along `b`, restricted further to `T` in the intrinsic
  family, equals the restriction of `x` to `T` in the ambient family.
- `exists_intrinsic_rootForm_factor`: for every relative root `χ` of `T` in `M_J`
  there is `c > 0` such that the intrinsic form satisfies
  \(\langle x, \chi\rangle_{M_J} = c\,\langle x, \chi\rangle_G\) for all `x` in the
  real character space of `T`. The factor depends only on `χ`. This theorem
  assumes that the relative Weyl group of `T` in `G` is finite (a `Fintype`
  instance).
- `isIntrinsicRegularParameter_iff`: a complex parameter `λ` of `P_I` satisfies
  `IsIntrinsicRegularParameter R λ` if and only if, for every positive relative
  root `χ` of `T` in `M_J` whose restriction to the split component of `P'` is
  nonzero, `R` is smaller than the intrinsic form of the restriction to `T` of the
  real part of `λ`, paired with `χ`.

## Proof

The first theorem holds because the torus embedding into `P'` followed by `b` is
the torus embedding into `P_I`: both have the same composite into `G`, and
`P_I ⟶ G` is a monomorphism (`torus_comp_ambientParabolicHom`).

For the second, a root `χ` of `M_J` is a root of `G`. The real coroot of `χ` is
the same in the two root systems, since the form of `G` is also invariant under
the Weyl group of `M_J` and the coroot is determined by the reflection. The
coroot formula \(\langle x, \chi^\vee\rangle = 2\langle x, \chi\rangle/\langle\chi,\chi\rangle\)
in both forms gives the factor as the ratio of the squared lengths of `χ`, which
is positive.

The third unfolds `IsIntrinsicRegularParameter`: the real root functional of the
root presentation of `P'` at the restricted parameter is the intrinsic form of
its restriction to `T`, which the first theorem identifies.

## Source

In P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
109107, (4.1), §4.1, p. 16, the relative Eisenstein series `E^Q_P(·, φ, λ)` is an
Eisenstein series of `P ∩ M_Q` in `M_Q` at the parameter `λ`; its region of
convergence is given by the roots of `M_Q`, while `λ` is a parameter of the
parabolic `P` of `G`. The comparison of the two regularity conditions on the
common torus is not stated in the source and is derived here.
