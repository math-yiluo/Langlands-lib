# Twists of the vanishing cycles of a strict chart followed by trivializations

Let `f : X ⟶ Spec (endRing k)` be a chart over the end trait of a field `k`,
`Λ` a commutative coefficient object, `B` a complex on `X`, and `W₀` a complex
on `Spec k`. Let `W = strictBaseLine f Λ W₀` be the pullback of `W₀` to the
strict chart. Let `S` be the maps of vanishing cycles of the strict-chart cone
system `chartConeSystem f h coeff` (for any coefficient comparisons `coeff`).
Let `θ = vanishingBaseLineTwist f Λ h W₀ B : Φ(B ⊗ W₀|_X) ⟶ Φ(B) ⊗ Li^* W`
be the twist of vanishing cycles (module
`Langlands.Correspondence.Laumon.VanishingBaseLineTwist`).

* `isVanishingBaseLineTrivialization_chart`: `θ` satisfies
  `IsVanishingBaseLineTrivialization` (module
  `Langlands.Correspondence.Laumon.LocalFourierBaseChange`). For every
  trivialization `t : W ≅ 𝟙`, `S` maps the induced isomorphism
  `(B ⊗ W₀|_X)^nr ≅ B^nr` (`strictBaseLineTrivialization`:
  `strictBaseLineTensorIso : (B ⊗ W₀|_X)^nr ≅ B^nr ⊗ W`, followed by
  `B^nr ◁ t` and the right unitor) to the map
  `θ ≫ (Φ(B) ◁ (Li^* t ≫ ε⁻¹)) ≫ ρ : Φ(B ⊗ W₀|_X) ⟶ Φ(B)`. Here `ε` is the
  unit comparison of `Li^*`.

SGA 7 XIII (2.1.2.4), printed p. 100, gives the specialization triangle
whose third vertex is the vanishing-cycles term. The compatibility proved here
is an internal consequence of the cone construction, on a fixed chart over `k`
with a fixed coefficient ring. It is the trivialization clause of
`IsVanishingBaseLineSystem`, which is part of the vanishing-cycles input
`VanishingBaseLineSystemStatement` of the reductions in module
`Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement`.

## Proof

After introducing `t` and unfolding `vanishingBaseLineTwist` to
`tensorTwist`, the goal is closed by `hkapply` (module
`Langlands.Tactic.KernelCongr`) with the lemma
`DerivedTensorCone.transportMap_comp_rightUnitor` (module
`Langlands.CategoryTheory.DerivedConeTensorTrivialization`) and two
hypotheses: the unit law `chartConeTensorHom_unit_hom₃` at the pullback of
`B` (module `Langlands.Correspondence.Laumon.ChartConeTensorUnit`), and the
invertibility of `ε⁻¹`.

`hkapply` assigns the variables of the lemma syntactically from the goal and
from the hypotheses. It then converts the lemma's conclusion to the goal by
heterogeneous congruence. The kernel checks the conversion, which unfolds:

* `S.map` to the transported map of the functorial cone of specialization;
* `strictBaseLineTrivialization` to the composite
  `strictBaseLineTensorIso ≫ (B^nr ◁ t) ≫ ρ`;
* the monoidal and categorical instances of the statement to those of the
  generic lemma.

Elaborating the generic lemma directly with the arguments of the statement
does not finish in reasonable time, because of these instance differences.
