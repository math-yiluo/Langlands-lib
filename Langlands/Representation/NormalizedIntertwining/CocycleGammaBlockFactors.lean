import Langlands.Representation.NormalizedIntertwining.CocycleGammaSingleBlock
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentDualFactors
import Langlands.Representation.RankinSelberg.LanglandsFactorDescent
import Langlands.Representation.RankinSelberg.TwoBlockDominantEqualDuality
import Langlands.Representation.RankinSelberg.RationalGammaExpressionProduct
import Langlands.Representation.RankinSelberg.SquareIntegrableDataPoleOrder

/-! # Gamma factors of a pair as products over square-integrable blocks -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear PadicField.TopologicalData RankinSelberg Classification
open MeasureTheory HarmonicAnalysis Polynomial LocalFactor

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

section RankIso

variable {T : F.TopologicalData}

/-- Irreducibility is invariant under rank isomorphism. -/
theorem rankIso_isIrreducible_iff {k m : ℕ}
    {A : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear k F.Carrier)}
    {B : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear m F.Carrier)}
    (h : letI := T.topology; RankIso A B) :
    letI := T.topology
    Representation.IsIrreducible A.representation ↔
      Representation.IsIrreducible B.representation := by
  let := T.topology
  obtain ⟨h, ⟨e⟩⟩ := h
  subst h
  exact isIrreducible_iff_of_equiv (SmoothRep.equivOfIso e)

/-- Essential square-integrability is invariant under rank isomorphism. -/
theorem rankIso_isEssentiallySquareIntegrable_iff {k m : ℕ}
    {A : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear k F.Carrier)}
    {B : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear m F.Carrier)}
    (h : letI := T.topology; RankIso A B) :
    letI := T.topology
    T.IsEssentiallySquareIntegrable A.representation ↔
      T.IsEssentiallySquareIntegrable B.representation := by
  let := T.topology
  obtain ⟨h, ⟨e⟩⟩ := h
  subst h
  exact T.isEssentiallySquareIntegrable_iff_of_equiv (SmoothRep.equivOfIso e)

/-- Langlands quotients are transported along equivalences of the quotient. -/
theorem isLanglandsQuotient_of_equiv {n : ℕ} (d : T.SquareIntegrableLanglandsDatum.{uV, uF} n)
    {π π' : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (hd : d.IsLanglandsQuotient π) (E : letI := T.topology; π.representation.Equiv π'.representation) :
    d.IsLanglandsQuotient π' := by
  let := T.topology
  obtain ⟨hirr, q, hq⟩ := hd
  refine ⟨(isIrreducible_iff_of_equiv E).mp hirr, E.toIntertwiningMap.comp q, fun w => ?_⟩
  obtain ⟨v, hv⟩ := hq (E.symm w)
  refine ⟨v, ?_⟩
  rw [Representation.IntertwiningMap.comp_apply, hv]
  exact E.apply_symm_apply w

end RankIso

variable (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)

/-- The epsilon relation is invariant under rank isomorphisms of both factors. -/
theorem rankIso_isPadicRankEpsilonFactor_iff
    (ν : letI := F.canonicalTopologicalData.topology; letI := borel F.Carrier
      AdditiveHaarMeasure F.Carrier) {k k' t t' : ℕ}
    {A : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, uV} ℂ (GeneralLinear k F.Carrier)}
    {A' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, uV} ℂ (GeneralLinear k' F.Carrier)}
    {B : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, uW} ℂ (GeneralLinear t F.Carrier)}
    {B' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, uW} ℂ (GeneralLinear t' F.Carrier)}
    (hA : letI := F.canonicalTopologicalData.topology; RankIso A A')
    (hB : letI := F.canonicalTopologicalData.topology; RankIso B B') {e : ℂˣ × ℤ} :
    letI := F.canonicalTopologicalData.topology
    IsPadicRankEpsilonFactor F ψ ν A.representation B.representation e ↔
      IsPadicRankEpsilonFactor F ψ ν A'.representation B'.representation e := by
  let := F.canonicalTopologicalData.topology
  obtain ⟨h, ⟨φ⟩⟩ := hA
  obtain ⟨h', ⟨φ'⟩⟩ := hB
  subst h h'
  exact IsPadicRankEpsilonFactor.congr_equiv (SmoothRep.equivOfIso φ) (SmoothRep.equivOfIso φ')

/-- The rank L-polynomial is invariant under rank isomorphisms of both factors. -/
theorem rankIso_isPadicRankLPolynomial_iff
    (ν : letI := F.canonicalTopologicalData.topology; letI := borel F.Carrier
      AdditiveHaarMeasure F.Carrier) {k k' t t' : ℕ}
    {A : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, uV} ℂ (GeneralLinear k F.Carrier)}
    {A' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, uV} ℂ (GeneralLinear k' F.Carrier)}
    {B : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, uW} ℂ (GeneralLinear t F.Carrier)}
    {B' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, uW} ℂ (GeneralLinear t' F.Carrier)}
    (hA : letI := F.canonicalTopologicalData.topology; RankIso A A')
    (hB : letI := F.canonicalTopologicalData.topology; RankIso B B') {P : ℂ[X]} :
    letI := F.canonicalTopologicalData.topology
    IsPadicRankLPolynomial F ψ ν A.representation B.representation P ↔
      IsPadicRankLPolynomial F ψ ν A'.representation B'.representation P := by
  let := F.canonicalTopologicalData.topology
  obtain ⟨h, ⟨φ⟩⟩ := hA
  obtain ⟨h', ⟨φ'⟩⟩ := hB
  subst h h'
  exact IsPadicRankLPolynomial.congr_equiv (SmoothRep.equivOfIso φ) (SmoothRep.equivOfIso φ')

/-- Construct the block gamma certificate of a pair of irreducible essentially
square-integrable representations from its JPSS epsilon factor and L-polynomials. -/
theorem isBlockPairGammaFactor_of_squareIntegrable
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ) {n t : ℕ}
    (hn : 0 < n) (ht : 0 < t)
    {A : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {D : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)}
    {ε : ℂˣ × ℤ} {P Pd : ℂ[X]} :
    letI := F.canonicalTopologicalData.topology
    letI := F.canonicalTopologicalData.valuativeRel
    letI := F.canonicalTopologicalData.localField
    letI : ∀ k : ℕ, IsTopologicalGroup (GeneralLinear k F.Carrier) :=
      fun k => F.canonicalTopologicalData.generalLinearTopologicalGroup k
    Representation.IsIrreducible A.representation →
    F.canonicalTopologicalData.IsEssentiallySquareIntegrable A.representation →
    Representation.IsIrreducible D.representation →
    F.canonicalTopologicalData.IsEssentiallySquareIntegrable D.representation →
    Representation.IsIrreducible A.contragredient.representation →
    F.canonicalTopologicalData.IsEssentiallySquareIntegrable A.contragredient.representation →
    Representation.IsIrreducible D.contragredient.representation →
    F.canonicalTopologicalData.IsEssentiallySquareIntegrable D.contragredient.representation →
    IsPadicRankEpsilonFactor F ψ ν.val A.representation D.representation ε →
    IsPadicRankLPolynomial F ψ ν.val A.representation D.representation P →
    IsPadicRankLPolynomial F (ψ.scale (-1)) ν.val A.contragredient.representation
      D.contragredient.representation Pd →
    IsBlockPairGammaFactor.{uF, uV} F ψ ν A D
      (rationalGammaExpression (residueReflection F) ε.1 ε.2 P Pd) := by
  let := F.canonicalTopologicalData.topology
  let := F.canonicalTopologicalData.valuativeRel
  let := F.canonicalTopologicalData.localField
  let : ∀ k : ℕ, IsTopologicalGroup (GeneralLinear k F.Carrier) :=
    fun k => F.canonicalTopologicalData.generalLinearTopologicalGroup k
  intro hA hAe hD hDe hAv hAve hDv hDve he hP hPd
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  obtain ⟨P', hP', hP'r⟩ :=
    exists_isLanglandsPairLPolynomial_of_squareIntegrable.{uF, uV, uV} ψ ν hA hAe hD hDe
  let νn : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData (ψ.scale (-1)) :=
    RankinSelberg.DominantRankTransport.negatedSelfDualHaar F ψ ν
  obtain ⟨Pd', hPd', hPd'r⟩ :=
    exists_isLanglandsPairLPolynomial_of_squareIntegrable.{uF, uV, uV} (ψ.scale (-1)) νn
      hAv hAve hDv hDve
  have hPP : P = P' := IsPadicRankLPolynomial.unique hP hP'r
  have hPdP : Pd = Pd' := IsPadicRankLPolynomial.unique hPd hPd'r
  subst hPP hPdP
  exact (show IsLanglandsPairGammaFactor.{uF, uV, uV} F ψ ν.val A D _ from
    ⟨ε, P, Pd, isLanglandsPairEpsilonFactor_of_squareIntegrable ψ ν.val hA hAe hD hDe he,
      hP', hPd', rfl⟩)

/-- Let `π` and `π'` be irreducible representations of `GL(r+1)` and `GL(t+1)`
with square-integrable Langlands data `d`, `dv`, `e`, `ev` presenting `π`, `π̃`,
`π'`, `π̃'`, whose blocks are matched, `d` with `dv` and `e` with `ev`, by
contragredience. Then the gamma factor of the pair `(π, π̃')` is the product,
over pairs of blocks `(δ, δ')` of `d` and `e`, of block gamma factors of the
pairs `(δ, δ̃')`. -/
theorem exists_blockPairGammaFactors
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ) {r t : ℕ}
    {π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (r + 1) F.Carrier)}
    {π' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (t + 1) F.Carrier)}
    (hπ' : letI := F.canonicalTopologicalData.topology; π'.IsAdmissible)
    (d dv : F.canonicalTopologicalData.SquareIntegrableLanglandsDatum.{max uF uV, uF} (r + 1))
    (e ev : F.canonicalTopologicalData.SquareIntegrableLanglandsDatum.{max uF uV, uF} (t + 1))
    (a : Fin d.shape.length ≃ Fin dv.shape.length)
    (b : Fin e.shape.length ≃ Fin ev.shape.length) :
    letI := F.canonicalTopologicalData.topology
    letI : ∀ k : ℕ, IsTopologicalGroup (GeneralLinear k F.Carrier) :=
      fun k => F.canonicalTopologicalData.generalLinearTopologicalGroup k
    d.IsLanglandsQuotient π → dv.IsLanglandsQuotient π.contragredient →
    e.IsLanglandsQuotient π' → ev.IsLanglandsQuotient π'.contragredient →
    (∀ j, RankIso (d.blocks j).contragredient (dv.blocks (a j))) →
    (∀ k, RankIso (e.blocks k).contragredient (ev.blocks (b k))) →
    ∀ {G : RationalFunctions},
    IsLanglandsPairGammaFactor.{uF, uV, uV} F ψ ν.val π π'.contragredient G →
    ∃ g : Fin d.shape.length → Fin e.shape.length → RationalFunctions,
      (∀ j k, IsBlockPairGammaFactor.{uF, uV} F ψ ν (d.blocks j) (e.blocks k).contragredient
        (g j k)) ∧ G = ∏ j, ∏ k, g j k := by
  let := F.canonicalTopologicalData.topology
  let := F.canonicalTopologicalData.valuativeRel
  let := F.canonicalTopologicalData.localField
  let : ∀ k : ℕ, IsTopologicalGroup (GeneralLinear k F.Carrier) :=
    fun k => F.canonicalTopologicalData.generalLinearTopologicalGroup k
  intro hd hdv he hev ha hb G hG
  obtain ⟨ε, P, Pd, hε, hP, hPd, rfl⟩ := hG
  obtain ⟨bd, Ed, hds⟩ := d.exists_withBlocks_isLanglandsQuotient.{uF, uV} hd
  obtain ⟨bdv, Edv, hdvs⟩ := dv.exists_withBlocks_isLanglandsQuotient.{uF, uV} hdv
  obtain ⟨bev, Eev, hevs⟩ := ev.exists_withBlocks_isLanglandsQuotient.{uF, uV} hev
  have he' : e.IsLanglandsQuotient π'.contragredient.contragredient :=
    isLanglandsQuotient_of_equiv e he (SmoothRep.equivOfIso (SmoothRep.bidualIso
      (GeneralLinear.compactOpen_cofinal F F.canonicalTopologicalData (t + 1)) π' hπ'))
  obtain ⟨be, Ee, hes⟩ := e.exists_withBlocks_isLanglandsQuotient.{uF, uV} he'
  obtain ⟨β, hβ, rfl⟩ := hε.2.2 (d.withBlocks bd Ed) (ev.withBlocks bev Eev) hds hevs
  obtain ⟨P₁, Q, hP₁, hQ, hPQ⟩ := squareIntegrableDataLFactor.{uF, uV, uV} p F ψ ν r t
    (d.withBlocks bd Ed) (ev.withBlocks bev Eev) π π'.contragredient hds hevs
  have hPP : P = P₁ := IsLanglandsPairLPolynomial.unique hP hP₁
  let νn := RankinSelberg.DominantRankTransport.negatedSelfDualHaar F ψ ν
  obtain ⟨P₂, Qd, hP₂, hQd, hPQd⟩ := squareIntegrableDataLFactor.{uF, uV, uV} p F
    (ψ.scale (-1)) νn r t (dv.withBlocks bdv Edv) (e.withBlocks be Ee) π.contragredient
    π'.contragredient.contragredient hdvs hes
  have hPPd : Pd = P₂ := IsLanglandsPairLPolynomial.unique hPd hP₂
  refine ⟨fun j k => rationalGammaExpression (residueReflection F) (β j (b k)).1
    (β j (b k)).2 (Q j (b k)) (Qd (a j) k), fun j k => ?_, ?_⟩
  · let Bk := SmoothRep.equivOfIso (SmoothRep.bidualIso
      (GeneralLinear.compactOpen_cofinal F F.canonicalTopologicalData _) (e.blocks k)
      (e.essentiallySquareIntegrable k).isAdmissible)
    refine isBlockPairGammaFactor_of_squareIntegrable ψ ν (d.shape.positive j)
      (e.shape.positive k) (d.irreducible j) (d.essentiallySquareIntegrable j)
      ((rankIso_isIrreducible_iff (hb k)).mpr (ev.irreducible (b k)))
      ((rankIso_isEssentiallySquareIntegrable_iff (hb k)).mpr
        (ev.essentiallySquareIntegrable (b k)))
      ((rankIso_isIrreducible_iff (ha j)).mpr (dv.irreducible (a j)))
      ((rankIso_isEssentiallySquareIntegrable_iff (ha j)).mpr
        (dv.essentiallySquareIntegrable (a j)))
      ((isIrreducible_iff_of_equiv Bk).mp (e.irreducible k))
      ((F.canonicalTopologicalData.isEssentiallySquareIntegrable_iff_of_equiv Bk).mp
        (e.essentiallySquareIntegrable k)) ?_ ?_ ?_
    · exact (rankIso_isPadicRankEpsilonFactor_iff ψ ν.val (RankIso.refl _) (hb k)).mpr
        ((IsPadicRankEpsilonFactor.congr_equiv (Ed j).symm (Eev (b k)).symm).mp (hβ j (b k)))
    · exact (rankIso_isPadicRankLPolynomial_iff ψ ν.val (RankIso.refl _) (hb k)).mpr
        ((IsPadicRankLPolynomial.congr_equiv (Ed j).symm (Eev (b k)).symm).mp (hQ j (b k)))
    · exact (rankIso_isPadicRankLPolynomial_iff (ψ.scale (-1)) ν.val (ha j)
        (RankIso.refl _)).mpr ((IsPadicRankLPolynomial.congr_equiv (Edv (a j)).symm
          ((Ee k).symm.trans Bk)).mp (hQd (a j) k))
  · rw [hPP, hPPd, hPQ, hPQd]
    refine Eq.trans ?_ ((TemperedLFactorGamma.rationalGammaExpression_prod (residueReflection F)
      (fun j => ∏ k, Q j (b k)) (fun j => ∏ k, Qd (a j) k)
      (fun j : Fin d.shape.length => ∏ k : Fin e.shape.length, (β j (b k)).1)
      (fun j => ∑ k, (β j (b k)).2)).trans
        (Finset.prod_congr rfl fun j _ =>
          TemperedLFactorGamma.rationalGammaExpression_prod _ _ _ _ _))
    congr 1
    · change ∏ i, ∏ k', (β i k').1 = _
      exact Finset.prod_congr rfl fun j _ => (b.prod_comp fun k' => (β j k').1).symm
    · change ∑ i, ∑ k', (β i k').2 = _
      exact Finset.sum_congr rfl fun j _ => (b.sum_comp fun k' => (β j k').2).symm
    · exact Finset.prod_congr rfl fun j _ => (b.prod_comp fun k' => Q j k').symm
    · exact (a.prod_comp fun j' => ∏ k, Qd j' k).symm

end Langlands.NormalizedIntertwining
