# Local trivialization of the rational Betti sheaf

`Langlands.Shimura.PEL.HarrisTaylorCMBettiRationalTrivialization` works over an
open `O` of `Sh_U(ℂ)` on which evaluation of the rational Betti sections
(`cmHarrisRationalBettiEvaluation`, module
`Langlands.Shimura.PEL.HarrisTaylorCMBettiRationalEvaluation`) is bijective at
every point of the preimage of `O` in `X × G(𝔸_f)`. It shows that the Betti
local system `cmHarrisLocalSystem D C ρ U` is constant on `O`.

## Main declarations

- `cmHarrisRationalBettiSectionTrivialization O hEval V hV`: for a subopen
  `V ≤ O`, a `K`-linear equivalence from the rational sections over `V` to the
  locally constant functions from `V` to the rational sections over `O`.
- `cmHarrisRationalBettiSectionTrivialization_restrict`: the equivalence
  commutes with restriction along inclusions of subopens.
- `cmHarrisBettiSheafRestrictionConstantIso O hEval`: the restriction of
  `cmHarrisLocalSystem` to `O` is isomorphic to the constant sheaf on `O` whose
  coefficient module is the space of rational sections over `O`.

## Proof

Given a section `t` over `V` and a point `x` of the preimage of `V`, bijectivity
of evaluation at `x` gives a unique section over `O` whose value at `x` is
`t x`. Equivariance of `t` shows that two points of the preimage with the same
image in `V` give the same section over `O`. Local constancy of `t` and of the
section over `O` makes the assignment locally constant. It therefore descends
through the quotient map to a locally constant function on `V`.

Conversely, a locally constant family of sections over `O`, evaluated at the
varying points of the preimage, gives a locally constant equivariant section
over `V`. The defining evaluation equation shows that the two constructions are
inverse to each other and commute with restriction. This naturality gives an
isomorphism of sheaves on `O`, between the restriction of the sheafified Betti
presheaf (through the unit of sheafification) and the sheaf of locally constant
functions, which is the constant sheaf (`Langlands.Topology.ConstantModuleSheaf`).

## Sources

R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §1, printed p. 655: a representation of `G` over a number field
(absolutely irreducible there) gives a local system of vector spaces on the complex points of
the Shimura variety. The Library models this local system by the rational Betti sections
`cmHarrisLocalSections` and their sheafification `cmHarrisLocalSystem` in
`Langlands.Shimura.PEL.HarrisTaylorCMBettiCohomology`, as `G(ℚ)`-equivariant locally constant
functions on the preimage in `X × G(𝔸_f)`; the double quotient is that of Harris and Taylor,
*The geometry and cohomology of some simple Shimura varieties*, §III.1, printed p. 92. The
trivialization in this module is derived from that equivariant-function definition; it is not
stated in the cited sources.
