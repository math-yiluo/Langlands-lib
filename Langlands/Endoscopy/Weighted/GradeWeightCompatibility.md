# Grades of an action and weights of a fixed cocharacter

Module `Langlands.Endoscopy.Weighted.GradeWeightCompatibility`, namespace
`Langlands.Endoscopy.Weighted.GradedNilpotent`.

Let `a` be an action of a group `H` on an affine group `G` over a field `k`, with `G` locally of
finite type. For a homomorphism `j : T ⟶ H` from a commutative group and a character `α` of `T`,
`a.lieWeightSpace j α` is the weight space of `α` for the action of `T` on `Lie(G)` through `a`.
The grades `grade a r` of an action of `μ_m` are such weight spaces. The file proves two facts.
First, the adjoint action of a point fixed by `a` preserves these weight spaces. Second, if `ν` is
a cocharacter of `G` whose image is fixed by `a`, then the `ν`-weight components of a vector of
such a weight space lie in the same weight space. Mathematically, the second fact holds because
the actions of `T` (through `a`) and of `𝔾_m` (through `ν`) on `Lie(G)` commute, so each preserves
the weight spaces of the other.

## Results

- `differential_adjoint_of_act_eq`. Let `h` be a point of `H` and `g` a point of `G` over a test
  algebra `A` with `a.act h g = g`. Then the differential of `a` at `h` commutes with `Ad(g)` on
  `Lie(G)(A)`. The proof computes both sides on dual-number points: `a.act h` is a group
  automorphism, and it fixes the constant point of `g`.
- `universalAdjointCoefficients_mem_lieWeightSpace`. Let `i` be a split torus in `G` whose points
  are fixed by `a` over every test algebra. Then every universal adjoint coefficient
  (`splitTorus.universalAdjointCoefficients`) of a vector `X` of `a.lieWeightSpace j α` lies in
  `a.lieWeightSpace j α`. The coefficient of `X` of exponent `m` is the `m`-th group-algebra
  coefficient of `Ad(t) X`, for the universal point `t` of the torus. The differential of `a` at a
  constant point commutes with taking coefficients (`Lie.kernelCoefficient_differential`) and,
  by the previous lemma, with `Ad(t)`. It multiplies `X` by the value of `α`.
- `adjoint_mem_lieWeightSpace`. If a point `g ∈ G(k)` stays fixed by `a` over every test algebra,
  then `Ad(g)` preserves `a.lieWeightSpace j α`.
- `cocharacterComponent ν χ`. The `χ`-component of a vector of `Lie(G)` for a cocharacter `ν`. It
  is read off from the universal adjoint coefficients of `ν`, transported to the split torus of
  rank one by `splitTorus.gmIso`, as in `isInternal_weightSpace_of_isSplitTorus`. The file proves
  that the component lies in `weightSpace ν χ` (`cocharacterComponent_mem`). On a weight space
  `weightSpace ν χ₀`, the `χ₀`-component is the identity and the other components vanish
  (`cocharacterComponent_of_mem`). If the image of `ν` is fixed by `a`, the components of a vector
  of `a.lieWeightSpace j α` lie in that weight space (`cocharacterComponent_mem_lieWeightSpace`).
- `exists_leading_mem_lieWeightSpace`. Let the image of `ν` be fixed by `a` and write `V` for
  `a.lieWeightSpace j α`. Then every `v ∈ V ∩ 𝔤(≥ n; ν)` has a leading term `r ∈ V ∩ 𝔤(n; ν)` with
  `v - r ∈ 𝔤(≥ n + 1; ν)`; here `𝔤(≥ n; ν)` is `weightAtLeast ν n`. The leading term is the
  component of weight `n`. That `v - r ∈ 𝔤(≥ n + 1)` is checked on each weight space `𝔤(i)` with
  `i ≥ n`, using `cocharacterComponent_of_mem`.
- `act_comp_eq_of_isRepresentedBy`. If `j : C ⟶ G` represents the fixed subgroup of `a`, every
  point of `G` that factors through `j` is fixed by every point of `H`.

The theorem `exists_leading_mem_lieWeightSpace` raises `maxHeartbeats` to `1600000`.
