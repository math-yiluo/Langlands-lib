# Tempered characters determine regular orbital integrals on groups with compact centre

`Langlands.Archimedean.HarishChandraTemperedOrbitalSeparationStatement.{uE,uH,uG}` is the
spectral half of Bouaziz (1994), Corollary 3.3.2(c), p. 582, for the whole group in the
compact-centre case. Bouaziz attributes (c) to Arthur (1983), Theorem 1.1.1, and writes that
"elle découle de a) et de l'analogue non stable du lemme 5.3 de [S-1]". Here [S-1] is
Shelstad (1979). Her Lemma 5.3, p. 40, concerns a function `f` in the Schwartz space `𝒞(G)`
(defined on pp. 35 and 38). It states that all stable orbital integrals of `f` vanish if and
only if `χ_φ(f) = 0` for every tempered parameter `φ`, where `χ_φ` is the stable tempered
character attached to `φ`. This statement is the non-stable analogue of the implication from
characters to orbital integrals, on smooth compactly supported tests: orbital integrals in
place of stable orbital integrals, and irreducible tempered characters in place of the stable
characters `χ_φ`.

## Statement

Take the setting of `HarishChandraTemperedCharacterDensityStatement`. Let `E : Type uE` be
a finite-dimensional real normed space and `I : ModelWithCorners ℝ E H` boundaryless, with
`H : Type uH`. Let `G : Type uG` be a Hausdorff, second countable real Lie group modelled on
`I`, with a Borel measurable structure. Assume `G` is of the Harish-Chandra class and its
centre is compact. Let `K` be a compact subgroup that is maximal among compact subgroups, and
let `μ` be a Haar measure on `G`. Let `f : ManifoldTestFunction I G` be a smooth compactly
supported test such that `D f = 0` for every `D` with `IsTemperedCharacter I K μ D`. Here
`IsTemperedCharacter I K μ D` means the following. `D` is an invariant distribution and is
the trace character `f ↦ tr π(f)` of a jointly continuous, irreducible, unitary,
`K`-admissible Hilbert representation `π`. This `π` carries a differentiated action on its
`K`-finite vectors and has `K`-finite matrix coefficients in `L^p(G, μ)` for every `p > 2`.
Then `HasVanishingRegularOrbitalIntegrals I f`: the integral of `f` against every
measure that is finite on compact sets, invariant under inner automorphisms, and carried by
the conjugacy class of a regular semisimple element is zero (see
`HarishChandraRegularOrbitalMeasure.md`).

## Relation to the source

As explained in `HarishChandraRegularOrbitalMeasure.md`, the conclusion is the vanishing at
`f` of every regular orbital integral, with any normalization. Shelstad proves her lemma by
downward induction on the conjugacy classes of Cartan subgroups (pp. 40–41). Fix a Cartan
subgroup `T`, and suppose the stable orbital integrals of `f` vanish on every larger Cartan
subgroup. In place of the stable orbital function `Ψ_f^T` on `T`, she considers the
normalized function `Ξ = (∏ ξ_α) Ψ_f^T` (p. 40). By the induction hypothesis, `Ξ` extends to
a Schwartz function on `T`. At each point its Fourier transform is either zero or a
constant multiple of `χ_φ(f)` for a tempered parameter `φ` attached to that point. So the
Fourier transform vanishes, `Ξ = 0`, and `Ψ_f^T` vanishes on `T`. The compact-centre hypothesis and the choice of `K` and `μ` match the
target statement `HarishChandraTemperedCharacterDensityStatement`. Changing `μ` multiplies
each tempered character by a positive constant and leaves the hypothesis unchanged.

Together with `HarishChandraRegularOrbitalDensityStatement`, this statement gives
`HarishChandraTemperedCharacterDensityStatement`. If every tempered character vanishes on
`f`, then every regular orbital integral of `f` vanishes, and then every invariant
distribution vanishes on `f`. By the pointwise-closure criterion for spans of linear
functionals, this is the density of the span of the tempered characters.
