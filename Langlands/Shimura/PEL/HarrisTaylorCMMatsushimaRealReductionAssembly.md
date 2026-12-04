# The real reduction from the distinguished-factor comparisons

The reduction uses the actual cochain complex of the Harris pair. The
finite-dimensional factor has scalar Casimir by Schur's lemma. The
intertwiners to that factor separate vectors, so the scalar acts on the full
coefficient as well. The distinguished Casimir comparison gives the same
scalar on the Harris module when its tensor cohomology is nonzero.

A nonzero class supplies a nonzero cocycle. Restriction along
`harrisDistinguishedLie` preserves the cocycle condition and detects the
cochain because the distinguished factor surjects onto the quotient by the
compact Lie algebra. A nonzero value is detected after projecting each
coefficient factor. To choose the projections, contract the tensor value
against a linear functional on the other factor, then use separation by
intertwiners. The resulting alternating map is a nonzero relative cocycle
with an irreducible special unitary module and an irreducible regular
finite-dimensional coefficient. The relative coboundaries vanish for the
common Casimir eigenvalue, so this cocycle defines a nonzero relative class.

The lemma `cmHarrisMatsushimaRealReduction_of_factor_inputs` takes the two
coefficient comparisons, the Casimir comparison, and the vanishing of
equal-Casimir coboundaries as proposition arguments.

## Source and provenance

The assembly derives the special unitary reduction by restriction and
projection on the Harris cochain complex. It uses the Casimir comparisons
underlying Borel–Wallach (2000), I.5.3(ii), and Vogan–Zuckerman (1984),
Proposition 5.4(c). The reduction itself and its cochain argument (the
restriction along the distinguished Lie inclusion, the tensor contractions
and the choice of detecting intertwiners) are derived in this module.

- R. E. Kottwitz, *On the `λ`-adic representations associated to some
  simple Shimura varieties*, Invent. Math. 108 (1992), §1, printed
  pp. 654–655: the real group setting, namely the multiplier kernel and
  its real points as a product of unitary groups. The opening paragraph of
  printed p. 658 records the middle-degree consequence for regular
  coefficients, which this module does not formalize. Registered
  `kottwitz-1992-lambda-adic-simple-shimura`, SHA256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
  Representations of Reductive Groups*, 2nd ed. (2000), I.4.1–4.2 and
  I.5.1–5.3, printed pp. 15–17: relative Lie algebra cohomology, and
  Theorem I.5.3(ii), which for a finite-dimensional `U` gives
  `H^q(𝔤, K; U ⊗ V) = 0` for all `q` when the contragredient of `U` and
  `V` have different infinitesimal (or central) characters. The module
  uses the analogous implication for the Casimir scalar. Registered
  `borel-wallach-2000-continuous-cohomology-2nd-ed`, SHA256
  `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
- D. A. Vogan and G. J. Zuckerman, *Unitary representations with non-zero
  cohomology*, Compositio Math. 53 (1984), Proposition 5.4, printed
  p. 74: by (b), the relative cohomology `H^*(𝔤, 𝔨, H_K ⊗ F)` vanishes
  unless the Casimir operator acts by the same scalar on `H_K` and on
  `F`; by (c), when the scalars agree it is isomorphic to
  `Hom_𝔨(Λ^* 𝔭, H_K ⊗ F)`, the space of relative cochains. The module
  uses this case in the form that the relative coboundaries vanish.
  Registered `vogan-zuckerman-1984-unitary-nonzero-cohomology`, SHA256
  `ccaaf5ad243ccb85d3db629ff7677ca5b80b7e2d71e502d21fa1b773863b78a4`.
