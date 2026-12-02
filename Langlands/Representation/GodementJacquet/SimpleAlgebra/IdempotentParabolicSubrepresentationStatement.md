# Irreducible representations with a nonzero Jacquet module embed in induced representations

Module `Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentParabolicSubrepresentationStatement`,
namespace `Langlands.GodementJacquet.SimpleAlgebra`. It states one proposition,
`IdempotentParabolicSubrepresentationStatement`, and contains no proof.

In words: let `B` be a central simple algebra over a finite extension `F` of `ℚ_p`, `π` an
irreducible admissible representation of `Bˣ`, and `e ≠ 0, 1` an idempotent of `B` such that
the vectors `π(u) v − v`, `u ∈ U_e = 1 + e B (1 − e)`, do not span the whole space. Then `π` is
a subrepresentation of a normalized induced representation `Ind(Bˣ, P_e, σ' ⊗ σ'')` with `σ'`,
`σ''` irreducible admissible representations of the unit groups of the corners `e B e` and
`(1 − e) B (1 − e)`. This is Proposition 2.12 of Godement–Jacquet (1972) combined with their
description (2.8) of the irreducible admissible representations of a product of two groups.

## Library notation

* `F : PadicField p` with `TF : F.TopologicalData` is a finite extension of `ℚ_p` with its
  local-field topology; `TF.valuativeRel` and `TF.localField` make it a nonarchimedean local field
  (`IsNonarchimedeanLocalField`).
* `B` and its corners `he.Corner = e B e`, `he.one_sub.Corner = (1 − e) B (1 − e)` (Mathlib's
  `IsIdempotentElem.Corner`) carry their module topologies over `F`; the unit groups carry
  Mathlib's topology of units.
* `Langlands.IsAdmissible π` (module `Langlands.Representation.Smooth.Definitions`) says that
  every vector is fixed by an open subgroup and that the fixed vectors of each open subgroup form
  a finite-dimensional space; `IsIrreducible` is Mathlib's irreducibility.
* `upperCornerUnits F he` (module
  `Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicGroup`) is the group
  `U_e = 1 + e B (1 − e)`, the unipotent radical of the parabolic subgroup
  `P_e = {g ∈ Bˣ : (1 − e) g e = 0}`.
* `Jacquet.Localization.relations π U 1` (module `Langlands.Representation.Jacquet.Localization`)
  is the span of the vectors `π(u) v − v`, `u ∈ U`, `v ∈ V`; the quotient of `V` by it is the
  (unnormalized) Jacquet module of `π` along `U`.
* `idempotentInduced F he σ' σ''` (module
  `Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInduction`) is the
  normalized induced representation: right translation on the functions `f : Bˣ → V' ⊗ V''`
  fixed under right translation by an open subgroup and satisfying
  `f(p g) = δ_P(p)^{1/2} (σ'(e p e) ⊗ σ''((1 − e) p (1 − e))) f(g)` for `p ∈ P_e`, with `δ_P`
  the modulus of conjugation on `U_e`.
* `π.IntertwiningMap ρ` is Mathlib's type of `G`-equivariant linear maps from `π` to `ρ`.

## The statement

`IdempotentParabolicSubrepresentationStatement` is the following proposition. Let `p` be a
prime, `F : PadicField p` with `TF : F.TopologicalData`, and `B : Type` a finite-dimensional
`F`-algebra with `Algebra.IsCentral F B` and `IsSimpleRing B`, with its module topology. Let
`π : Representation ℂ Bˣ V` with `Langlands.IsAdmissible π` and `π.IsIrreducible`. Let `e : B`
with `he : IsIdempotentElem e`, `e ≠ 0`, `e ≠ 1`, and

`Jacquet.Localization.relations π (upperCornerUnits F he) 1 ≠ ⊤`.

Then there are complex vector spaces `V'`, `V''` (in `Type`), representations
`σ' : Representation ℂ (e B e)ˣ V'` and `σ'' : Representation ℂ ((1 − e) B (1 − e))ˣ V''` that
are admissible and irreducible, and an intertwining map
`T : π.IntertwiningMap (idempotentInduced F he σ' σ'')` that is injective.

Since `π` is irreducible, a nonzero intertwining map from `π` is injective; the statement asks
for injectivity directly.

## Relation with Godement–Jacquet

By Wedderburn's theorem `B ≅ M_m(D)` with `D` a central division algebra. An idempotent
`e ≠ 0, 1` is conjugate to `diag(1_{m'}, 0_{m''})` with `m', m'' ≥ 1`, and the subgroups `P_e`
are the groups of rational points of the maximal proper `F`-parabolic subgroups of `GL_m(D)`,
`U_e` that of the unipotent radical of `P_e`, with Levi quotient
`P_e / U_e ≅ (e B e)ˣ × ((1 − e) B (1 − e))ˣ ≅ GL_{m'}(D) × GL_{m''}(D)` (page of the module
`IdempotentInduction`).

Godement–Jacquet define `V(P)` as the space of vectors `v` with `∫_{U'} π(u) v du = 0` for some
compact open subgroup `U'` of `U` ((2.11), printed p. 24). For smooth `π`, in particular for
admissible `π`, this is the span of the
vectors `π(u) v − v`, `u ∈ U` (see (2.12), printed pp. 24–25, and the page of the module
`IdempotentInduction`). So the hypothesis says `V(P_e) ≠ V`.

* Proposition 2.12 (printed pp. 25–26): if `P` is a maximal proper parabolic subgroup, `π` is
  admissible and irreducible, and `V(P) ≠ V`, then there is an admissible irreducible
  representation `τ` of `P / U` such that `π` is a subrepresentation of `Ind(G, P, τ)`. The proof
  (printed pp. 25–26) takes an irreducible quotient `σ` of the `P`-module `V / V(P)` (which is
  of finite type), puts `τ = δ_P^{-1/2} σ`, and maps `v` to the function `g ↦ class of π(g) v`;
  this is a nonzero, hence injective, intertwining map from `π` into `Ind(G, P, τ)` in the
  normalization (2.8.1). The last line of the printed statement on p. 26 reads "`τ` is a
  subrepresentation of `Ind(G, P, τ)`"; the preceding proof on p. 26 and the use of (2.12) in
  the proof of Theorem 2.14 on p. 27 (`π ⊂ Ind(G, P, σ)`) show that the embedded representation
  is `π`, which is the reading used here.
* Admissibility of the inducing representation (printed p. 26). When the ambient algebra is
  simple, which is the case of central simple `B` considered here, Godement–Jacquet apply
  Corollary 2.9.6 (printed p. 20) directly to the whole irreducible representation `τ` of
  `P / U`, which satisfies their smoothness condition (2.2). The factor-by-factor argument on
  the same page concerns a non-simple ambient algebra, a product (2.1) of simple ones, and is
  not needed here.
* (2.8) (printed p. 10): once `τ` is known to be admissible and irreducible, (2.8) applied to
  `P / U ≅ GL_{m'}(D) × GL_{m''}(D)` writes it as an external tensor product `τ ≅ σ' ⊗ σ''` of
  irreducible admissible representations `σ'` of `GL_{m'}(D)` and `σ''` of `GL_{m''}(D)`. Then
  `Ind(G, P, τ) ≅ idempotentInduced F he σ' σ''`.

Combining these steps gives the proposition.

## Origin

The proposition is the step of the Godement–Jacquet reduction to absolutely cuspidal
representations (Theorem 2.14, printed p. 26, and §3, printed pp. 46–47) that places an
irreducible admissible representation which is not absolutely cuspidal inside a representation
induced from a maximal parabolic subgroup. It is stated for every central simple algebra; the
induced representation is formulated with idempotents of `B`, as in the module
`IdempotentInduction`, so that no identification of `B` with a matrix algebra is needed.

## Sources

* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF
  page − 10). (2.8), printed p. 10. The induced representation, (2.8.1)–(2.8.2), printed
  pp. 11–12. Corollary 2.9.6, printed p. 20. `V(P)`, (2.11) and (2.12), printed pp. 23–25.
  Proposition 2.12 and its proof, printed pp. 25–26. Theorem 2.14, printed p. 26, and its
  proof, printed p. 27.
