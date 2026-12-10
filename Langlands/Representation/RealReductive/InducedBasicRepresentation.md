# The basic representations π_{δ,ν}

Module `Langlands.Representation.RealReductive.InducedBasicRepresentation`, namespace
`Langlands.RealReductive`. It defines the representation `π_{δ,ν} = P.basicRepresentation δ ν`
of the item D7.2 of the design note `notes/representation/real-reductive-groups-design.md`
(work package WP7). The predicates `IsBasicData P δ ν` and `IsFineBasicData P δ ν` of the same
item, which single out the data `(P, δ, ν)`, are in the module
`…RealReductive.BasicRepresentation`.

Notation. `R : RealReductiveGroup 𝔸 G` is a linear real reductive group with maximal compact
subgroup `K = R.maximalCompact`. `P : ParabolicPair R` is a parabolic pair with Langlands
decomposition `P = M A N` (module `…RealReductive.Parabolic`), split component
`𝔞 = P.splitPart` and complex dual `𝔞_ℂ^* = P.ComplexDual`; `M = P.zeroLeviSubgroup`. The
module uses

- from `…RealReductive.InducedRepresentation`: `P.normalizedInduction σ ν`, the normalized
  induced representation `Ind_{MAN}^G(σ ⊗ e^ν ⊗ 1)` of `G`, for a Hilbert representation `σ` of
  `M` and `ν ∈ 𝔞_ℂ^*`;
- from `…RealReductive.BasicRepresentation`: `IsBasicData` and `IsFineBasicData`, which the
  definitions here do not use but which describe the data for which they are meant.

## The definition

`P.basicRepresentation δ ν`, for a Hilbert representation `δ` of `M` and `ν ∈ 𝔞_ℂ^*`, is by
definition `P.normalizedInduction δ ν`, a Hilbert representation of `G` in the universe of
`normalizedInduction`. The theorem `basicRepresentation_eq` records the equality
`P.basicRepresentation δ ν = P.normalizedInduction δ ν`, which holds by `rfl`.

The definition applies to every Hilbert representation `δ` of `M` and every `ν`. It does not
assume `IsBasicData` or `IsFineBasicData`; a statement about the basic representations takes
one of these predicates as a separate hypothesis. The notation `π_{δ,ν}` refers to data
satisfying one of them.

## The induced representation in the source and in the Library

*Source.* Knapp 1986, Ch. VII, §1, printed p. 168, takes a linear connected reductive group `G`,
a Langlands decomposition `S = MAN` of a parabolic subgroup, `ρ = ½ ∑_{α ∈ Γ⁺} (dim 𝔤_α) α`
over the roots of `(𝔤, 𝔞)` positive for `N`, an irreducible unitary representation `σ` of `M` on
`V^σ` and `ν ∈ (𝔞′)^ℂ`. The induced picture (7.2) of `ind_{MAN}^G(σ ⊗ exp ν ⊗ 1)` is the
completion of the space of continuous `F : G → V^σ` with
`F(x m a n) = e^{-(ν + ρ) log a} σ(m)⁻¹ F(x)` for the norm `‖F‖² = ∫_K |F(k)|² dk`, with `G`
acting by `F ↦ F(g⁻¹ ·)`. The normalization by `ρ` is Knapp's.

*Library.* `P.normalizedInduction σ ν` starts from smooth rather than continuous vectors, for
every Hilbert representation `σ` of `M` and every linear real reductive `G`.
`P.normalizedInductionSmooth σ ν` (module `…RealReductive.Induction`) is the space of
functions `F : G → σ.Space`, smooth along the one-parameter subgroups `t ↦ exp(tX)`, with
`F(g m a n) = a^{-(ν + ρ_P)} σ(m)⁻¹ F(g)` for `m ∈ M`, `a = exp X ∈ A`, `n ∈ N`, where
`a^{-(ν + ρ_P)} = exp(-(ν(X) + ρ_P(X)))` and `ρ_P = P.rho` is the half-sum of the positive
roots counted with the dimensions of their root spaces (module `…RealReductive.Parabolic`).
The space `P.normalizedInductionSpace σ ν` is the closure in `L²(K, σ.Space)` of the
restrictions to `K` of these functions, and `G` acts by the continuous extension
`P.normalizedInductionRep σ ν` of left translation `F ↦ F(g⁻¹ ·)` (module
`…RealReductive.InductionRepresentation`). The Lean definition thus extends Knapp's convention
to all Hilbert representations `δ` of `M` and to the groups of the Library; it uses the
Library's smooth model of the induced space.

## Basic representations of Clozel–Delorme

Clozel and Delorme (1990, printed p. 193) take `G = 𝐆(ℝ)`, the real points of a connected
reductive group `𝐆` defined over `ℝ`. On printed p. 194 they fix a cuspidal parabolic subgroup
`P = M A N`, write `M^` for the irreducible unitary representations of `M` that are nondegenerate
limits of discrete series in the sense of Knapp–Zuckerman (1982, Part II, §12), and call the
representation induced from `δ ⊗ e^ν ⊗ 1`, for `δ ∈ M^` and `ν` in the complexified dual of `𝔞`,
*basic*. For such `G`, and for data `(P, δ, ν)` with `P.IsFineBasicData δ ν`, whose `δ` is
irreducible and unitary on `M` in its given norm, `P.basicRepresentation δ ν` is the
representation induced from `δ ⊗ e^ν ⊗ 1` in the sense of Knapp (7.2), realized in the Library's
smooth model. For basic data whose `δ` is a unitary nondegenerate limit that is not fine,
it is the induced representation of the same form from the wider family `IsBasicData`.

## Sources

- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: Ch. VII, §1, (7.2), printed p. 168 (the induced picture of
  `ind_{MAN}^G(σ ⊗ exp ν ⊗ 1)` and the half-sum `ρ`).
- L. Clozel and P. Delorme, *Le théorème de Paley-Wiener invariant pour les groupes de Lie
  réductifs. II*, Ann. Sci. École Norm. Sup. (4) 23 (1990), 193–228 (source
  `clozel-delorme-1990-invariant-paley-wiener-II`): printed p. 193 (`G` the real points of a
  connected reductive group over `ℝ`) and printed p. 194 (cuspidal parabolic subgroups, the set
  `M^` and the basic representations).
