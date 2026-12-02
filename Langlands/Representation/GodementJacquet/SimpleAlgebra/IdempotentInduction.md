# Normalized parabolic induction along an idempotent of a simple algebra

Module `Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInduction`, namespace
`Langlands.GodementJacquet.SimpleAlgebra`. It defines, for an idempotent `e` of an algebra `B`,

* the Levi projection `parabolicCornerHom` of the group `P_e` onto the product of the unit
  groups of the corners `e B e` and `(1 − e) B (1 − e)`;
* the character `parabolicHalfModulus` (`δ_P^{1/2}`) of `P_e`;
* the normalized induced representation `idempotentInduced` (`Ind(Bˣ, P_e, σ' ⊗ σ'')`);
* the predicate `IsAbsolutelyCuspidal`, the Jacquet-vanishing condition of Godement–Jacquet
  (2.13);

together with the lemmas these constructions need (multiplicativity of the corner maps,
local compactness of `Bˣ`, closedness of the upper-corner subgroup `U_e`).

The domains differ. The Levi projection and the predicate `IsAbsolutelyCuspidal` are defined
for an algebra `B` over a field `F`, with no topology. The half-modulus and the induced
representation, with the topological lemmas, require `F` to be a nonarchimedean local field and
`B` to be a finite-dimensional `F`-algebra with its module topology. Within these domains every
idempotent `e` is allowed. When `B ≅ M_m(D)` is central simple over a nonarchimedean local field
and `e ≠ 0, 1`, the constructions are the objects of Godement–Jacquet (1972), §2, for the group
`G = GL_m(D) = Bˣ` and its maximal proper parabolic subgroups, written intrinsically in terms of
idempotents of `B` instead of block matrices, with the restrictions on the inducing
representations and on `π` stated below.

## Parabolic subgroups given by idempotents

Let `e` be an idempotent of `B`. The Library module
`Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicGroup` defines

* `parabolicSubalgebra F he`, the subalgebra of `x ∈ B` with `(1 − e) x e = 0`;
* `parabolicUnits F he : Subgroup Bˣ`, the image of its units; for finite-dimensional `B` it is
  the group of units `g` with `(1 − e) g e = 0` (`mem_parabolicUnits_iff_of_finite`). Call it
  `P_e`;
* `upperCornerUnits F he : Subgroup Bˣ`, the upper-corner subgroup `U_e = 1 + e B (1 − e)`.

For a general algebra, `P_e` need not be a parabolic subgroup nor `U_e` a unipotent radical: in
`B = F[ε]/(ε²) × F` with `e = (1, 0)` one has `e B (1 − e) = 0`, so `U_e` is trivial and
`P_e = Bˣ`, while the unit group of `B` has the nontrivial unipotent normal subgroup
`{(1 + aε, 1)}`. The comparison with Godement–Jacquet below is for central simple `B`.

If `B = M_m(D)` and `e = diag(1_{m'}, 0_{m''})`, then `e B e ≅ M_{m'}(D)`,
`(1 − e) B (1 − e) ≅ M_{m''}(D)`, `P_e` is the group of block upper triangular matrices
`(g' u; 0 g'')` and `U_e` the group of matrices `(1 u; 0 1)`: this is the description of a
maximal proper parabolic subgroup and its unipotent radical in Godement–Jacquet, printed
pp. 13–14. Every idempotent of `M_m(D)` is conjugate to one of these, so for central simple
`B` the subgroups `P_e` with `e ≠ 0, 1` are the groups of rational points of the maximal proper
`F`-parabolic subgroups of `GL_m(D)`, and `U_e` is the group of rational points of the
unipotent radical of `P_e`.

## The Levi projection

The corners `e B e` and `(1 − e) B (1 − e)` are Mathlib's `he.Corner` and `he.one_sub.Corner`
(`IsIdempotentElem.Corner`), rings with unit `e` and `1 − e`.

* `toCorner he x = e x e`, as an element of `he.Corner` (`toCorner_val`).
* `cornerPart F he` and `complementPart F he` are the monoid homomorphisms
  `x ↦ e x e` and `x ↦ (1 − e) x (1 − e)` on `parabolicSubalgebra F he`. They are
  multiplicative there because `(1 − e) y e = 0` gives `y e = e y e` and
  `(1 − e) x = (1 − e) x (1 − e)`.
* `parabolicUnitsEquiv F he` identifies the units of `parabolicSubalgebra F he` with
  `parabolicUnits F he`.
* `parabolicCornerHom F he : parabolicUnits F he →* (he.Corner)ˣ × (he.one_sub.Corner)ˣ` is
  `p ↦ (e p e, (1 − e) p (1 − e))` (`parabolicCornerHom_fst_val`, `parabolicCornerHom_snd_val`).
  For block matrices it sends `(g' u; 0 g'')` to `(g', g'')`. Its kernel is `U_e`, and it
  identifies `P_e / U_e` with the Levi group `GL_{m'}(D) × GL_{m''}(D)` of Godement–Jacquet.
* `parabolicUnits_le_normalizer F he`: `P_e` normalizes `U_e`.
* `lower_eq_zero_of_mem_parabolicUnits`: an element `g` of `P_e` satisfies `(1 − e) g e = 0`.

## Topology

In this section `F` is a nonarchimedean local field (`IsNonarchimedeanLocalField F`) and `B` a
finite-dimensional `F`-algebra with its module topology; `Bˣ` has Mathlib's topology of units.

* `locallyCompactSpace_units`: `Bˣ` is locally compact (it is open in `B`,
  `BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal`, and `B` is locally compact).
* `isTopologicalGroup_units`: `Bˣ` is a topological group.
* `isClosed_upperCornerUnits`: `U_e` is closed in `Bˣ`; it is the set of `g` with
  `e (g − 1) (1 − e) = g − 1`.

These hold for every finite-dimensional `F`-algebra `B` with its module topology.

## The modulus character and the induced representation

`parabolicHalfModulus F he : parabolicUnits F he →* ℂˣ` is
`HaarModulus.closedHalfCharacter` (module `Langlands.Group.HaarModulus`) for the closed subgroup
`U_e` and the subgroup `P_e` of its normalizer: the positive square root of the modulus
`δ_P(p)` of conjugation by `p` on `U_e`, defined by `d(p u p⁻¹) = δ_P(p) du` for a Haar measure
`du` on `U_e`, regarded as a complex character. This is the function `δ_P` of
Godement–Jacquet, printed p. 12. For `p = (g' u; 0 g'')` in `GL_m(D)`,
`δ_P(p) = |ν(g')|^{m'' d} |ν(g'')|^{−m' d}`, with `ν` the reduced norm.

Let `σ'` be a complex representation of `(he.Corner)ˣ` on `V'` and `σ''` one of
`(he.one_sub.Corner)ˣ` on `V''`.

* `idempotentInducingRepresentation F he σ' σ''` is the representation
  `p ↦ δ_P(p)^{1/2} · σ'(e p e) ⊗ σ''((1 − e) p (1 − e))` of `P_e` on `V' ⊗[ℂ] V''`: the external
  tensor product of `σ'` and `σ''` (Mathlib's `Representation.tprod`), pulled back along
  `parabolicCornerHom`, twisted by `parabolicHalfModulus` (`Langlands.twist`).
* `idempotentInduced F he σ' σ''` is `Induction.smoothInduced (parabolicUnits F he)` of that
  representation (module `Langlands.Representation.Induction.Definitions`). Its space is the
  space of functions `f : Bˣ → V' ⊗ V''` with
  `f(p g) = δ_P(p)^{1/2} (σ'(e p e) ⊗ σ''((1 − e) p (1 − e))) f(g)` for `p ∈ P_e`, `g ∈ Bˣ`,
  that are fixed under right translation by some open subgroup of `Bˣ`; `Bˣ` acts by right
  translation, `(h · f)(g) = f(g h)`.

The definition accepts arbitrary representations `σ'` and `σ''`. Godement–Jacquet induce
representations satisfying their condition (2.2) (printed p. 8: the stabilizer of every vector
is open, that is, smooth representations). For smooth `σ'` and `σ''` and central simple `B`
with `e ≠ 0, 1`, `idempotentInduced F he σ' σ''` is `Ind(G, P, σ)` of Godement–Jacquet, printed
pp. 11–12, conditions (2.8.1) `f(p g) = δ_P(p)^{1/2} σ(p) f(g)` and (2.8.2) (right invariance
under an open subgroup), with `σ = σ' ⊗ σ''` regarded as a representation of `P` trivial on
`U`. The same normalization is used
by `Langlands.Aubert.General.normalizedInductionFunctor` (module
`Langlands.Representation.Aubert.General.Parabolic`), whose inducing representation is
`p ↦ δ_P(p)^{1/2} σ(m(p))`.

## Absolutely cuspidal representations

For a representation `π` of `Bˣ` on `V`, `Jacquet.Localization.relations π U_e 1` (module
`Langlands.Representation.Jacquet.Localization`) is the span of the vectors `π(u) v − v`,
`u ∈ U_e`, `v ∈ V`.

`IsAbsolutelyCuspidal F π` says: for every idempotent `e` of `B` with `e ≠ 0` and `e ≠ 1`,
`Jacquet.Localization.relations π (upperCornerUnits F he) 1 = ⊤`.

The predicate is the Jacquet-vanishing condition of Godement–Jacquet (2.13), imposed on an
arbitrary representation of the units of an arbitrary algebra; it does not require `π` to be
admissible or irreducible. Godement–Jacquet apply the term "absolutely cuspidal" only to
admissible irreducible representations, and for these the two notions agree, as follows.
Godement–Jacquet define, for a maximal proper parabolic subgroup `P` with unipotent radical
`U`, the space `V(P)` of vectors `v` with `∫_{U'} π(u) v du = 0` for some compact open subgroup
`U'` of `U` ((2.11), printed p. 24), and call an admissible irreducible `π` absolutely cuspidal
if `V(P) = V` for every such `P` ((2.13), printed p. 26). The comparison is for central simple
`B` over a nonarchimedean local field. For a smooth representation `V(P)` is
the span of the vectors `π(u) v − v`: by (2.12) (printed pp. 24–25) these vectors lie in `V(P)`;
conversely, if `∫_{U'} π(u) v du = 0` then
`v = vol(U')⁻¹ ∫_{U'} (v − π(u) v) du`, a finite sum because `v` is fixed by an open subgroup
of `U'`. (`U_e` is the union of its compact open subgroups, since it is isomorphic to the additive
group of the `F`-vector space `e B (1 − e)`.) So for admissible irreducible `π` the predicate
says `V(P_e) = V` for every maximal proper parabolic subgroup `P_e`, which is the class of
absolutely cuspidal representations of (2.13).

When `B` is a division algebra its only idempotents are `0` and `1`, so the condition is vacuous
and every representation satisfies `IsAbsolutelyCuspidal F π`. For example the trivial action of
`Bˣ` on `ℂ²` satisfies it; this representation is admissible but reducible, so it is not
absolutely cuspidal in Godement–Jacquet's sense, which applies only to irreducible
representations. In Godement–Jacquet's sense every admissible irreducible representation of the
units of a division algebra is absolutely cuspidal, since (2.13) is then empty (printed p. 27,
the case of relative semisimple rank `0`); they treat these representations in §4.

## Sources

* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF
  page − 10). §2, printed p. 8: condition (2.2). Printed pp. 11–12: parabolic subgroups, the modulus `δ_P`, the induced
  representation `Ind(G, P, σ)`, (2.8.1)–(2.8.2). Printed pp. 13–14: block form of a maximal
  parabolic subgroup of `GL(m, H)`. Printed pp. 23–26: `V(P)`, (2.11), (2.12), Proposition 2.12
  and the definition (2.13) of absolutely cuspidal representations. Printed p. 27: the rank-zero
  case, in which (2.13) is empty.
