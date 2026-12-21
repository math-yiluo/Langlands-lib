# Extension by zero from a parabolic inside an open subgroup

Module: `Langlands.Endoscopy.GenericIntertwining.ComponentZeroExtension`.

## Setting

`G` is a locally compact nonarchimedean group, `D : Parabolic G` a parabolic datum
(subgroups `D.P = D.M ⋉ D.N`), and `H ≤ G` an open subgroup with `D.P ≤ H`. The
typical case is `G = O(2n, F)`, `H = SO(2n, F)` its identity component, and a
parabolic of `O(2n)` contained in `SO(2n)`, as in AGIKMS Remark D.2.2 (tex label
`appa-o1`), where the test functions are taken in `C_c^∞(G°(F))` and the argument is
applied to `G° = SO_{2n}`.

`Component.part hN` (module `ComponentModel`) is the parabolic `D ∩ H` of `H`, and
`Component.leviPart hN π` the restriction of `π` to its Levi `D.M ∩ H`. Since
`D.M ≤ D.P ≤ H`, this Levi is all of `D.M`.

## Declarations

- `Component.radical_le (hP : D.P ≤ H) : D.N ≤ H`. The unipotent radical lies in
  `D.P`, so in `H`. This supplies the hypothesis of `part` and `leviPart`.
- `Component.zeroCoefficient ho hP π`. The identity linear map of the carrier `V`, as
  an intertwining map from the normalized coefficient representation of `part` on
  `D.P ∩ H` (the representation `p ↦ δ^{1/2}(p) π(m(p))` of AGIKMS §1.7) to the
  normalized coefficient representation of `D` restricted along `D.P ∩ H ≃ D.P`. It
  intertwines because the modulus half-character and the Levi projection of `part`
  agree with those of `D` on `D.P ∩ H` (`part_half`, which uses that `H` is open, and
  `part_projection`).
- `Component.zeroExtension ho hP π`. An intertwining map of `H`-representations
  from the normalized induction `(part _).ind (leviPart _ π)` on `H` to the restriction
  to `H` of the normalized induction `D.ind π` on `G`. It is the composite of the
  map induced by `zeroCoefficient` with `Reflection.stageInclusion` (module
  `ComponentInduction`), which realizes induction in stages through the open subgroup
  `H` and takes the summand of sections supported on `H`.
- `Component.zeroExtension_eval`. For a section `f` on `H` and `x : G`, the value of
  the extended section at `x` is `f(x)` if `x ∈ H` and `0` otherwise.
- `Component.zeroExtension_eval_mem`, `Component.zeroExtension_eval_not_mem`. The two
  cases of `zeroExtension_eval`: the extension has the original values on `H` and
  vanishes off `H`.

## Mathematical content

When `D.P ≤ H` with `H` open, a smooth section `f` of `Ind_{P ∩ H}^{H} π` on `H` extends
by zero to a smooth section of `Ind_P^G π` on `G`: the extension is left
`P`-equivariant because `P ≤ H` preserves both `H` and its complement, and it is
locally constant because `H` is open and closed. The modulus characters of `P` in `G`
and of `P ∩ H` in `H` agree, because `H` is open, so no renormalization is needed.
Mathematically the image is the `H`-stable subspace of sections supported in `H`; the
module proves the evaluation formula and does not state this description of the image.
This is
the comparison used to pass between induction on `O(2n)` and on `SO(2n)` for
parabolics inside `SO(2n)`, on sections supported in the identity component.

## Provenance

Derived. The construction is the standard extension by zero for induction from a
subgroup of an open subgroup (Mackey restriction to an open subgroup, one double coset
contained in `H`). It is implemented from `Reflection.stageInclusion` and
`Reflection.stageInclusion_eval` of `ComponentInduction` and from `Component.part`,
`part_half` and `part_projection` of `ComponentModel`. The source context is AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*
(arXiv 2410.13504v3), Remark D.2.2 for the passage from `O_{2n}` to `SO_{2n}`, and §1.7
for normalized parabolic induction.
