# Reduction of the gamma factors of non-split simple algebras to three premises

Module `Langlands.Representation.GodementJacquet.SimpleAlgebra.NonsplitSimpleAlgebraGammaReductionStatement`,
namespace `Langlands.GodementJacquet.SimpleAlgebra`. It defines the proposition
`NonsplitSimpleAlgebraGammaReductionStatement`.

The existence of Godement–Jacquet gamma factors for the irreducible admissible
representations of `GL_m(D)`, `D` a central division algebra of degree `d ≥ 2` over a finite
extension of `ℚ_p`, follows from three inputs drawn from Godement–Jacquet (1972).

* (A) the zeta data of the absolutely cuspidal representations of such groups (§§4–5);
* (B) the passage of zeta data to representations induced from maximal parabolic subgroups
  (modelled on Theorem 3.4, which assumes the full assertions of Theorem 3.3 for the inducing
  representations and their contragredients);
* (C) the embedding of an irreducible admissible representation that is not absolutely
  cuspidal into a representation induced from a maximal parabolic subgroup (Proposition 2.12
  with (2.8)).

The implication formalizes a reduction to absolutely cuspidal representations using the
maximal-parabolic steps of §§2–3.

## The statement

`NonsplitSimpleAlgebraGammaReductionStatement` is the implication

`NonsplitAbsolutelyCuspidalZetaDataStatement → IdempotentInductionZetaDataStatement →
IdempotentParabolicSubrepresentationStatement →
Langlands.Automorphic.DivisionHeckeClass.NonsplitSimpleAlgebraGammaExistsStatement`.

The four propositions are:

* `NonsplitAbsolutelyCuspidalZetaDataStatement` (module
  `Langlands.Representation.GodementJacquet.SimpleAlgebra.NonsplitAbsolutelyCuspidalZetaDataStatement`):
  for a finite extension `F` of `ℚ_p` with its local-field topology, residue cardinality `q` and
  normalized absolute value `|·|`, a central simple `F`-algebra `B` of dimension `n²` with no
  `F`-algebra isomorphism to `M_n(F)` (with its module topology and Borel σ-algebra), and a
  nontrivial unitary additive character `ψ` of `F`, every irreducible admissible absolutely
  cuspidal representation `π` of `Bˣ` satisfies `HasSimpleZetaData q |·| n ψ π`.
* `IdempotentInductionZetaDataStatement` (module
  `Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInductionZetaDataStatement`):
  for every central simple `B` of dimension `n²`, every idempotent `e ≠ 0, 1` whose corners
  `e B e` and `(1 − e) B (1 − e)` have dimensions `n'²` and `n''²`, and admissible
  representations `σ'`, `σ''` of the corner unit groups on which `Fˣ` acts by scalars,
  `HasSimpleZetaData` for `σ'` (with `n'`) and for `σ''` (with `n''`) give
  `HasSimpleZetaData` for the normalized induced representation `idempotentInduced F he σ' σ''`
  (with `n`).
* `IdempotentParabolicSubrepresentationStatement` (module
  `Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentParabolicSubrepresentationStatement`):
  if `π` is an irreducible admissible representation of `Bˣ` and `e ≠ 0, 1` an idempotent such
  that the vectors `π(u) v − v`, `u ∈ U_e = 1 + e B (1 − e)`, do not span the whole space, then
  there are irreducible admissible `σ'`, `σ''` of the corner unit groups and an injective
  intertwining map from `π` into `idempotentInduced F he σ' σ''`.
* `NonsplitSimpleAlgebraGammaExistsStatement` (module
  `Langlands.Automorphic.NonsplitSimpleAlgebraGammaExistsStatement`): for `F`, `q`, `|·|`, `B`
  non-split of dimension `n²` (module topology, Borel σ-algebra), `ψ` and every irreducible
  admissible representation `π` of `Bˣ`, there are a nonzero rational function `gam` and an
  additive Haar measure on `B` such that `gam` is a Godement–Jacquet gamma factor
  (`IsSimpleGammaFactor`) for the functions on `B` that vanish off `Bˣ` and whose restriction to
  `Bˣ` lies in the span of the smooth matrix coefficients of `π`.

`HasSimpleZetaData` (module `Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaData`)
records consequences of assertions (1), (2) and (4) of Godement–Jacquet Theorem 3.3. For each
pair `Φ`, `f`, the shifted zeta integrals `Z(Φ, s + (n − 1)/2, f)` and `Z(Φ̂, s + (n − 1)/2, f̌)`
converge absolutely on right half-planes, have rational continuations `R`, `R'` in `q^(-s)`,
and satisfy
`R'(q^(-(1 − s))) = γ(q^(-s)) R(q^(-s))` with one nonzero `γ` and one Haar measure for all `Φ`
and all coefficients `f`. `idempotentInduced` and `IsAbsolutelyCuspidal` are defined in the
module `Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInduction`.

## Why the implication holds

By Wedderburn's theorem `B ≅ M_m(D)` with `D` a central division algebra of dimension `d²`, and
`B` is non-split exactly when `d ≥ 2`. Godement–Jacquet finish the reduction on printed
pp. 46–47. By Theorem 2.14 an irreducible admissible `π` is a component of a representation
induced from absolutely cuspidal representations of the Levi factor of some parabolic subgroup.
Proposition 3.5 passes the assertions of Theorem 3.3 to such induced representations. The
authors explain that Proposition 3.5 reduces to Theorem 3.4 by induction and transitivity of
induction. Corollary 3.6 passes the assertions to the components.

The implication uses strong induction on `n = m d` and only needs the maximal parabolic
subgroups. If `π` is absolutely cuspidal, (A) applies. Otherwise some idempotent `e ≠ 0, 1`
has `V(P_e) ≠ V`, and (C) embeds `π` into the representation induced from irreducible admissible `σ'`, `σ''` of
`(e B e)ˣ ≅ GL_{m'}(D)` and `((1 − e) B (1 − e))ˣ ≅ GL_{m''}(D)` with `m', m'' < m`. These
corners are again non-split central simple algebras (with the same `D`), so by induction `σ'`
and `σ''` have zeta data. Schur's lemma gives scalar central actions, so (B) gives zeta data
for the induced representation. The coefficients of the subrepresentation `π` are coefficients
of the induced representation, so `π` has zeta data (the subrepresentation case of Corollary 3.6).
Rational continuation from a right half-plane is unique for `q > 1`, which holds for the residue
cardinality of `F`. Thus the equation for the chosen continuations also holds for every pair of
continuations in the conclusion `IsSimpleGammaFactor`.

## Sources

* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF
  page − 10). (2.8), printed p. 10. Proposition 2.12, printed pp. 25–26. Theorem 2.14, printed
  p. 26. Theorem 3.3, printed pp. 30–31. Theorem 3.4, printed p. 36. Proposition 3.5 and
  Corollary 3.6, printed p. 46; the end of the reduction to absolutely cuspidal representations,
  printed pp. 46–47. §4, printed pp. 48–55. §5, printed pp. 56–72.
