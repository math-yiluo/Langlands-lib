# Jacquet nonvanishing at a simple-stratum cut

Module `Langlands.BushnellKutzko.SplitTypeJacquet.CutJacquet`. Notation as in `CutIdempotent`,
`SupportFact` and `CutSimpleStratum`: for a chain normalized by `Eˣ` with cuspidal layer data
`a` on its relative chain, `ε = cutF j` is the projection onto the layers before the cut `j`
and `ζ_E = zetaE j` is the automorphism `ϖ_E ε + (1 - ε)`. The space is `V = F^n`.

- `jacquet_of_cut_support`: let `[𝔄, s, 0, β]` be a simple stratum in `End_F(F^n)` with a
  choice of defining sequence, with `β` the image of an element of `E` and `Eˣ` normalizing
  the chain of `𝔄`, and let `J = J(β, 𝔄)`. Let `0 < j < e`, where `e` is the period of the
  centralizer chain. Let `ρ` be an irreducible finite-dimensional complex representation of
  `J` that is trivial on `J ∩ U^k(𝔄')` for some lattice chain order `𝔄'` and some `k`
  (`IsSmoothRepresentation`). Suppose that `ζ_E` intertwines `ρ` with itself and that every
  `y ∈ upperGroup ε` which intertwines `ρ` and satisfies `ζ_E y ζ_E⁻¹ ∈ J` lies in `J`. Let
  `π` be a smooth complex representation of `GL_n(F)` with a nonzero `J`-map from `ρ` to
  `π`, where `J` acts through the identification of `GL_n(F)` with `Aut_F(F^n)`. Then
  `HasProperJacquetModule π` holds: there are a proper block shape `B` and `g ∈ GL_n(F)`
  such that the coinvariants of `π` under the conjugate by `g` of the unipotent radical of
  the standard parabolic of `B` are nonzero.

Proof. Let `ϖ_F` be a uniformizer of `F` and `ζ = ϖ_F ε + (1 - ε)` (`zeta`). The module
`PositiveDepthNonmaximalTypeJacquetReduction` gives a subring `R ⊆ 𝔄` with `J = U(𝔄) ∩ R`
(`exists_jAlgebra`) and, from it, the hypotheses of `IsHeckeContraction` for `ζ`, the upper,
Levi and lower groups of `ε`, and `J`; the Iwahori factorization of `J` is taken from
`isTypeContraction_zetaE`. Since the off-diagonal corners of `𝔄` lie in its radical
(`cutF_offDiagonal`), a power of `ζ` conjugates `J ∩ upperGroup ε` into the congruence
subgroup on which `ρ` is trivial (`pow_conj_mem_unitFiltration`). By
`exists_zetaF_factorization`, `ζ = v ζ_E^d` with `v ∈ J` commuting with `ζ_E`. The two
hypotheses on `ρ` and `IsTypeContraction.heckeMean_injective_translate` of the module
`HeckeSupport` then give, for every `r`, an intertwiner of `ρ` at `ζ^r` whose Hecke mean is
injective on `Hom_J(ρ, π)`. By `not_subsingleton_coinvariants_of_heckeInjective` of the
module `TypeHeckeJacquet`, the coinvariants of `π` under `upperGroup ε` are nonzero. As
`ε ≠ 0, 1` (`cutF_ne_zero`, `cutF_ne_one`), `exists_blockShape` gives a proper block shape
and a conjugate of its unipotent radical contained in `upperGroup ε`; its coinvariants
surject onto those of `upperGroup ε`, and `coinvariantsMapEquiv` transports the statement
from `Aut_F(F^n)` to `GL_n(F)`.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), proof of (8.3.3): Lemmas (8.3.9) and (8.3.10), printed pp. 294–295 (PDF
pp. 306–307). There `ζ` has blocks `ϖ_E` and `1`, it intertwines the representation `ϑ''`
of `J'' = H¹(β, 𝔄')(J(β, 𝔄') ∩ P')`, an element `φ` of the Hecke algebra supported on
`J'' ζ J''` is shown to be invertible by proving that the support of `φ * ψ` lies in `J''`,
and (8.3.11), (7.4.5) and (7.3.7), as cited on printed p. 295, give that `V^{ϑ''}` maps
isomorphically onto the `ϑ'_{U'}`-isotypic component of the Jacquet module. The theorem here
keeps the group `J(β, 𝔄)` and its representation, takes the two properties of `ζ_E` that the
book derives from (7.2.19) and (5.3.2) as hypotheses, and concludes only that some proper
Jacquet module is nonzero, which is the first assertion of (8.3.3), printed p. 291 (PDF
p. 303). In place of the invertibility of a Hecke algebra element it uses the injectivity of
Hecke means on `Hom_J(ρ, π)` and the criterion of `TypeHeckeJacquet`, at powers of a
uniformizer of `F`. These changes are internal to the Library.
