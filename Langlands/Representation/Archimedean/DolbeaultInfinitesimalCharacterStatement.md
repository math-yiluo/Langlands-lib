# The infinitesimal character on the `𝔭⁻`-invariants and the Dolbeault index

Lean module: `Langlands.Representation.Archimedean.DolbeaultInfinitesimalCharacterStatement`. It
states one proposition, `DolbeaultInfinitesimalCharacterStatement` (a `Prop`-valued definition,
namespace `Langlands.Archimedean`), and proves nothing. The objects are those of the modules
`HermitianGrading` and `DolbeaultComplex`.

## Setting and conventions

`(𝔤, K)` is a `HarishChandraPair` with `𝔤` finite-dimensional (`[FiniteDimensional ℂ L]`) and
`G` a Hermitian grading of it, with eigenspaces `𝔭⁺` and `𝔭⁻` of `ad H₀` (eigenvalues `1`, `−1`).
`U(𝔨) → U(𝔤)` is `envelopingKInclusion`, `U(𝔤) 𝔭⁻` is `minusLeftIdeal`, and `K` acts on `U(𝔤)`
by `envelopingAd`.

`F` is a `𝔤`-module (`πF`); `E` is a `𝔨`-module (`σ`) with an action `σK` of `K`, and
`j : E → F` is an injective `𝔨`-map whose image consists of `𝔭⁻`-invariants
(`πF(Y) j(e) = 0` for `Y ∈ 𝔭⁻`), so that `E` is identified with a `𝔨`-submodule of `F^{𝔭⁻}`. No
action of `K` on `F` is needed.

*The complex* (module `DolbeaultComplex`). `V` is a `𝔤`-module (`π`) with an action `ρ` of `K`
satisfying `ρ(k) π(X) v = π(Ad(k) X) ρ(k) v` (the last condition of `IsGKModule`) and nothing
else. `C^q(V; E)` (`dolbeaultCochains`) is the space of alternating maps `(𝔭⁻)^q → Hom(E, V)`
equivariant for `𝔨` and `K`, `H^q(C^•(V; E))` (`dolbeaultCohomology`) is cocycles modulo
coboundaries, and `I(V; E)` (`dolbeaultIndex`) is `Σ_{q ≤ dim 𝔭⁻} (−1)^q dim C^q(V; E)`. `u_E`,
`z_V` and `z_F` are images in `End(E)`, `End(V)` and `End(F)` (`UniversalEnvelopingAlgebra.lift`).

## The statement

`DolbeaultInfinitesimalCharacterStatement` is the conjunction of:

(a) if `z ∈ U(𝔤)` acts on `F` by a scalar `χ` and `u ∈ U(𝔨)` satisfies `z − u ∈ U(𝔤) 𝔭⁻`, then
`u_E = χ · 1`;

(b) if `σK(k) σ(X) e = σ(Ad(k) X) σK(k) e` for all `k`, `X`, `e`, and `z` is central in `U(𝔤)`,
fixed by `K`, acts on `F` by `χ`, and `z_V − χ` is bijective on `V`, then every
`H^q(C^•(V; E))` is zero, and `I(V; E) = 0` when every `C^q(V; E)` is finite-dimensional.

*Why it holds.* (a): for `e ∈ E`, `z j(e) = u j(e)` because `j(e)` is killed by `𝔭⁻`, and
`u j(e) = j(u_E e)` because `j` is a `𝔨`-map; so `j(χ e) = j(u_E e)` and `j` is injective. This
uses neither the centrality of `u` nor its invariance, and holds for every `u` with
`IsCentreKPart z u`. (b): `HermitianCentreDecompositionStatement` gives `u` with
`IsCentreKPart z u`, (a) gives `u_E = χ · 1`, and `DolbeaultVanishingStatement` applies with
`μ = χ`.

## Changes from the informal formulation

* "`E` is a `(𝔨, K)`-submodule of the `𝔭⁻`-invariants of `F`" is written with an injective
  `𝔨`-map `j`; no action of `K` on `F` is assumed, and the compatibility between `σK` and `σ`
  is assumed in (b), where it is used.
* "`V` is a `(𝔤, K)`-module" is weakened to the compatibility condition above; the vanishing of
  the cohomology is stated as well, and "when the index is defined" is the hypothesis that every
  `C^q(V; E)` is finite-dimensional.

## Sources

* J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
  607–616 (file `Labesse--Pseudo-coefficients tres cuspidaux et K-theorie--1991.pdf`, SHA256
  `dd9de6d6e201eba79be88239c926c698a815a3a1a4712f3308437b153fc7926a`), §2, pp. 609–610: the
  vanishing of the index off the infinitesimal character (Proposition 2, proved there by a
  citation).
* A. Knapp and D. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  1995 (file `Knapp-Vogan--Cohomological induction and unitary representations (book)--1995.pdf`,
  SHA256 `c41bc01a21f09a611f033a502dcdc3eceb34f4c854c274dbf3bfc7a8bc84d824`): Lemma 4.123
  (printed p. 301) and Theorem 4.149 (Casselman–Osborne, printed p. 312), whose combination for
  the parabolic subalgebra `𝔨 ⊕ 𝔭⁻` is the argument above.
