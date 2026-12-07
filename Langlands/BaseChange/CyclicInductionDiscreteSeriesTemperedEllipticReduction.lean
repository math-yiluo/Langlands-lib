import Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedStatement
import Langlands.BaseChange.CyclicInductionKappaEllipticGenericTemperedStatement
import Langlands.BaseChange.CyclicInductionKappaLiftEllipticStatement
import Langlands.BaseChange.CyclicInductionKappaLiftUniqueProof

/-!
# Temperedness of `κ`-lifts of discrete series from `κ`-ellipticity

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
5.3, Corollary 2 (printed p. 152), following the source's proof. Let `π` be an irreducible
admissible `κ`-lift of an irreducible square-integrable representation `τ` of `GL_m(E)`. Lift
existence (Theorem 8.1 (A)(i)) gives an irreducible unitarizable generic `κ`-lift `π'` of `τ`,
and uniqueness of `κ`-lifts (3.11, Corollary, proved by `cyclicInductionKappaLiftUnique`) gives
`π' ≅ π`. By (3.11) and Proposition 5.2, `π'` is `κ`-elliptic; by Lemma 5.3, Corollary 1 and
unitarity, `π'` is tempered, hence so is `π`.

This module defines `CyclicInductionDiscreteSeriesTemperedEllipticReductionStatement`, the
implication from the three input statements to `CyclicInductionDiscreteSeriesTemperedStatement`,
and proves it (`cyclicInductionDiscreteSeriesTempered_of_elliptic`). See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u v uV uW

/-- Henniart–Herb 5.3, Corollary 2, from lift existence (Theorem 8.1 (A)(i)), `κ`-ellipticity of
`κ`-lifts of discrete series ((3.11) with Proposition 5.2) and temperedness of unitarizable
generic `κ`-elliptic representations (Lemma 5.3, Corollary 1), at the universes `u` of the base
field, `v` of the extension field, `uV` of the space of the lift and `uW` of the space of the
discrete series. Uniqueness of `κ`-lifts enters through its proof. -/
def CyclicInductionDiscreteSeriesTemperedEllipticReductionStatement : Prop :=
  CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, uW} →
    CyclicInductionKappaLiftEllipticStatement.{u, v, uV, uW} →
    CyclicInductionKappaEllipticGenericTemperedStatement.{u, v, uV} →
    CyclicInductionDiscreteSeriesTemperedStatement.{u, v, uV, uW}

/-- Henniart–Herb 5.3, Corollary 2, by the source's argument: the unitarizable generic `κ`-lift
given by lift existence is isomorphic to `π`, is `κ`-elliptic, and is therefore tempered. -/
theorem cyclicInductionDiscreteSeriesTempered_of_elliptic :
    CyclicInductionDiscreteSeriesTemperedEllipticReductionStatement.{u, v, uV, uW} := by
  intro hLift hEll hTemp F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hσe₀
    W _ _ τ V _ _ π hπ A c hτirr hτ hπirr hlift
  have := LocalFieldTopology.generalLinear_t2Space F (m * d)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
  -- an irreducible unitarizable generic `κ`-lift, isomorphic to `π`
  obtain ⟨V', _, _, π', hπ', A', c', hπ'irr, hπ'u, hπ'gen, hlift'⟩ :=
    hLift F E σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hσe₀ W τ hτirr hτ
  obtain ⟨e⟩ := cyclicInductionKappaLiftUnique F E σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hσe₀ W τ
    hτ.isAdmissible V' π' hπ' A' c' V π hπ A c hτirr hπ'irr hπirr hlift' hlift
  let _ : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  have : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  -- `π'` is `κ`-elliptic
  obtain ⟨φ, hφ, hne⟩ := hEll F E σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hσe₀ W τ V' π' hπ' A' c'
    hτirr hτ hπ'irr hlift' Measure.haar
  -- hence tempered, and so is `π`
  exact (isTemperedRep_iff_of_equiv e).mp
    (hTemp F E σ₀ d m hcyc hm κ hκ hker V' π' hπ' A' hπ'irr hπ'u hπ'gen hlift'.2.1 Measure.haar
      φ hφ hne)

end Langlands.BaseChange
