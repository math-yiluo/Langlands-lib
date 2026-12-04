# Volumes of images of compact open cosets in `H \ G`

`Langlands.Analysis.Local.QuotientCosetVolume` proves
`quotientCosetVolume : QuotientCosetVolumeStatement`, together with the lemmas it collects.

## Setting

`G` is a topological group, `H` a subgroup of `G` with a right-invariant measure `μH`, and
`LeftQuotient H` the space `H \ G` of cosets `H g` with the quotient topology (module
`Langlands.Group.LeftQuotient`). The module `Langlands.Analysis.Local.QuotientMeasure` defines the
orbit average `quotientAverage H μH f : H g ↦ ∫_H f(h g) dμH(h)` of a function `f` on `G`, and
calls a measure `ν` on `H \ G` compatible with a measure `μG` on `G` and with `μH`
(`IsCompatible H μG μH ν`) when it is nonzero, regular and right-invariant, and the Weil
integral formula `∫_{H\G} quotientAverage H μH f dν = ∫_G f dμG` holds, with integrability, for
every continuous compactly supported `f : G → ℂ`.

For a subgroup `K` of `G` and `x ∈ G` the module defines

- `cosetSet K x = {g ∈ G | x⁻¹ g ∈ K}`, the coset `x K`;
- `conjugateIntersection H K x = {h ∈ H | x⁻¹ h x ∈ K}`, the intersection `H ∩ x K x⁻¹`;
- `cosetImage H K x`, the image of `x K` in `H \ G`.

`μ.real S` is the measure of `S` as a real number (`0` if it is infinite).

## Statement

`QuotientCosetVolumeStatement` (universe of `G`) is the conjunction of:

1. if `K` is open, the orbit average of the indicator function of `x K` is the indicator function
   of `cosetImage H K x` with value `μH(H ∩ x K x⁻¹)` (`quotientAverage_indicator_cosetSet`);
2. if `G` carries its Borel structure, `ν` is compatible with `μG` and `μH`, and `K` is compact
   and open, then `μH(H ∩ x K x⁻¹) · ν(cosetImage H K x) = μG(x K)` as real numbers
   (`measureReal_conjugateIntersection_mul_cosetImage`).

The module also proves `mem_cosetImage_iff` (`H g` lies in the image of `x K` if and only if
`h g ∈ x K` for some `h ∈ H`), that `x K` is open, closed or compact when `K` is
(`isOpen_cosetSet`, `isClosed_cosetSet`, `isCompact_cosetSet`), and that its image in `H \ G` is
open when `K` is open (`isOpen_cosetImage`, using that the quotient map is open).

## Proof

Part 1. The orbit average at `H g` is `∫_H 1_{x K}(h g) dμH(h) = μH({h | h g ∈ x K})`
(`integral_indicator_const`; the set is open in `H`, hence measurable). If `H g` is not in the
image of `x K`, this set is empty. Otherwise `h₀ g ∈ x K` for some `h₀ ∈ H`, say
`h₀ g = x k`, and `h g ∈ x K` if and only if `h h₀⁻¹ ∈ x K x⁻¹` (because `K` is a subgroup), so
the set is the preimage of `H ∩ x K x⁻¹` under right multiplication by `h₀⁻¹`, which has the same
measure since `μH` is right-invariant (`measure_preimage_mul_right`).

Part 2. Since `K` is open it is closed (`Subgroup.isClosed_of_isOpen`), so `x K` is clopen and
compact, and its indicator function is continuous (it is `LocallyConstant.charFn`) with compact
support. The Weil integral formula applied to it, together with part 1, gives
`ν(cosetImage H K x) · μH(H ∩ x K x⁻¹) = μG(x K)` as complex numbers (both integrals are
integrals of indicator functions of measurable sets, `integral_indicator_const`); taking real
numbers gives the statement.

## Source

Waldspurger uses this computation in the proof of his lemma VI 4 (printed p. 886): for the
centralizer `T_ψ` of `i_ψ(γ)` and the parahoric subgroup `I_{α^e,G}`, he evaluates the volume
`mes(T_ψ \ T_ψ i_ψ(g) I_{α^e,G})` in terms of `mes(I_{α^e,G})` and the measure of the
intersection of `T_ψ` with `i_ψ(g) I_{α^e,G} i_ψ(g)⁻¹`. Part 2 is this relation for an arbitrary
compact open subgroup and an arbitrary compatible quotient measure.

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), VI 4 (proof of the lemma, the volumes of the double
cosets `T_ψ \ T_ψ i_ψ(g) I_{α^e,G}`, printed p. 886).

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
