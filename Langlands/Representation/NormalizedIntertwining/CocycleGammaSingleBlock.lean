import Langlands.Representation.Classification.SquareIntegrableLanglandsClassificationProof
import Langlands.Representation.Classification.SquareIntegrableUnitarityProof
import Langlands.Representation.Classification.LanglandsDatumRealization
import Langlands.Representation.RankinSelberg.SupercuspidalLanglandsEpsilon
import Langlands.Representation.RankinSelberg.SquareIntegrableDataLFactorProof
import Langlands.Group.GL.OneBlockShape
import Langlands.Representation.RankinSelberg.SquareIntegrableDataPoleOrder

/-! # One-block Langlands data of essentially square-integrable representations -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear PadicField.TopologicalData RankinSelberg Classification
open MeasureTheory HarmonicAnalysis

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- The square-integrable Langlands datum with the single block `δ`. -/
def oneBlockDatum {m : ℕ} (hm : 0 < m)
    (δ : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear m F.Carrier))
    (hirr : letI := T.topology; Representation.IsIrreducible δ.representation)
    (hesi : letI := T.topology; T.IsEssentiallySquareIntegrable δ.representation) :
    T.SquareIntegrableLanglandsDatum.{uW, uF} m where
  shape := CuspidalSupport.LeviAdmissibility.oneBlock m hm
  blocks _ := δ
  irreducible _ := hirr
  essentiallySquareIntegrable _ := hesi
  unitaryExponent _ := (T.nonempty_unitaryExponentData hm hirr hesi).some
  antitone := fun _ _ _ => le_rfl

/-- A representation is equivalent to its composition with the reindex along `rfl`. -/
def reindexRflEquiv {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear m F.Carrier) V) :
    Representation.Equiv
      (ρ.comp (reindex (R := F.Carrier) (finCongr (rfl : m = m))).symm.toMonoidHom) ρ :=
  (Representation.Equiv.mk (LinearEquiv.refl ℂ V) fun g => by
    change ρ g = ρ ((reindex (R := F.Carrier) (finCongr rfl)).symm g)
    rw [reindex_finCongr_rfl]
    rfl).symm

/-- The one-block datum of `δ` induces a representation equivalent to `δ`. -/
def oneBlockDatumInducedEquiv {m : ℕ} (hm : 0 < m)
    (δ : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear m F.Carrier))
    (hirr : letI := T.topology; Representation.IsIrreducible δ.representation)
    (hesi : letI := T.topology; T.IsEssentiallySquareIntegrable δ.representation) :
    letI := T.topology
    (oneBlockDatum hm δ hirr hesi).induced.representation.Equiv δ.representation := by
  letI := T.topology
  letI := T.generalLinearTopologicalGroup m
  exact (T.singleBlockNormalizedProductEquiv (CuspidalSupport.LeviAdmissibility.oneBlock m hm)
    rfl (fun _ => δ.representation) (fun _ => δ.isSmooth) ⟨0, Nat.one_pos⟩).trans
    (reindexRflEquiv δ.representation)

/-- The one-block datum of `δ` has every representation equivalent to `δ` as a
Langlands quotient. -/
theorem oneBlockDatum_isLanglandsQuotient {m : ℕ} (hm : 0 < m)
    (δ : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear m F.Carrier))
    (hirr : letI := T.topology; Representation.IsIrreducible δ.representation)
    (hesi : letI := T.topology; T.IsEssentiallySquareIntegrable δ.representation)
    {π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier)}
    (E : letI := T.topology; δ.representation.Equiv π.representation) :
    (oneBlockDatum hm δ hirr hesi).IsLanglandsQuotient π := by
  let := T.topology
  let φ := (oneBlockDatumInducedEquiv hm δ hirr hesi).trans E
  exact ⟨(isIrreducible_iff_of_equiv E).mp hirr, φ.toIntertwiningMap,
    fun w => ⟨φ.symm w, φ.apply_symm_apply w⟩⟩

/-- An irreducible essentially square-integrable representation is a Langlands
quotient of a one-block datum in any universe. -/
theorem exists_isLanglandsQuotient_of_squareIntegrable {m : ℕ} (hm : 0 < m)
    {δ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier)}
    (hirr : letI := T.topology; Representation.IsIrreducible δ.representation)
    (hesi : letI := T.topology; T.IsEssentiallySquareIntegrable δ.representation) :
    ∃ d : T.SquareIntegrableLanglandsDatum.{uV, uF} m, d.IsLanglandsQuotient δ := by
  let := T.topology
  obtain ⟨σ, hσ, ⟨E⟩⟩ :=
    padicIrreducibleSmoothSmallRealization.{uF, max uF uV, uV} p F T m δ hirr
  exact ⟨oneBlockDatum hm σ hσ ((T.isEssentiallySquareIntegrable_iff_of_equiv E).mp hesi),
    oneBlockDatum_isLanglandsQuotient hm σ _ _ E.symm⟩

/-- A rank isomorphism to `B` from a representation equivalent to `ρ` gives an
equivalence of `ρ`, transported along any equality of ranks, with `B`. -/
theorem nonempty_equiv_of_rankIso {k m : ℕ}
    {A : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear k F.Carrier)}
    {B : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear m F.Carrier)}
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GeneralLinear k F.Carrier) V}
    (E : letI := T.topology; ρ.Equiv A.representation)
    (hr : letI := T.topology; RankIso A B) (h : k = m) :
    letI := T.topology
    Nonempty (Representation.Equiv
      (ρ.comp (reindex (R := F.Carrier) (finCongr h)).symm.toMonoidHom) B.representation) := by
  let := T.topology
  obtain ⟨h', ⟨e⟩⟩ := hr
  subst h'
  exact ⟨(reindexRflEquiv ρ).trans (E.trans (SmoothRep.equivOfIso e))⟩

/-- A square-integrable Langlands datum with an irreducible essentially
square-integrable Langlands quotient `δ` has a single block, equivalent to `δ`
after the rank transport. -/
theorem exists_singleBlock_of_isLanglandsQuotient {r : ℕ}
    (d : T.SquareIntegrableLanglandsDatum.{uV, uF} (r + 1))
    {δ : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (r + 1) F.Carrier)}
    (hesi : letI := T.topology; T.IsEssentiallySquareIntegrable δ.representation)
    (hd : d.IsLanglandsQuotient δ) :
    letI := T.topology
    ∃ h : d.shape.length = 1,
      Nonempty (Representation.Equiv (d.singleBlockRepresentation h) δ.representation) := by
  let := T.topology
  have hirr := hd.1
  let D := oneBlockDatum (Nat.succ_pos r) δ hirr hesi
  have hD : D.IsLanglandsQuotient δ :=
    oneBlockDatum_isLanglandsQuotient (Nat.succ_pos r) δ hirr hesi
      (Representation.Equiv.refl _)
  have hu : (d.universeLift.{uF, uV, uF}).IsLanglandsQuotient δ :=
    IsIrreducibleQuotient.of_equiv d.universeLiftInducedEquiv hd
  obtain ⟨e, he⟩ := (squareIntegrableLanglandsClassification.{uF, uV} F T (r + 1)
    (Nat.succ_pos r) _ D δ δ hu hD).mp ⟨Iso.refl δ⟩
  have h1 : d.shape.length = 1 := by
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    exact this
  refine ⟨h1, ?_⟩
  obtain ⟨h, he'⟩ := he (d.shape.singleBlockIndex h1)
  exact nonempty_equiv_of_rankIso (SmoothRep.universeLiftEquiv _) ⟨h, he'⟩ _

/-- The rank L-polynomial transports along rank equalities realized by the
entry-preserving reindex, followed by representation equivalences. -/
theorem isPadicRankLPolynomial_reindex_iff
    {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : letI := F.canonicalTopologicalData.topology; letI := borel F.Carrier
      AdditiveHaarMeasure F.Carrier}
    {k m t s : ℕ} (hk : k = m) (ht : t = s)
    {V W V' W' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    {π : Representation ℂ (GeneralLinear k F.Carrier) V}
    {σ : Representation ℂ (GeneralLinear t F.Carrier) W}
    {π' : Representation ℂ (GeneralLinear m F.Carrier) V'}
    {σ' : Representation ℂ (GeneralLinear s F.Carrier) W'}
    (φ : Representation.Equiv
      (π.comp (reindex (R := F.Carrier) (finCongr hk)).symm.toMonoidHom) π')
    (φ' : Representation.Equiv
      (σ.comp (reindex (R := F.Carrier) (finCongr ht)).symm.toMonoidHom) σ')
    {P : Polynomial ℂ} :
    IsPadicRankLPolynomial F ψ ν π σ P ↔ IsPadicRankLPolynomial F ψ ν π' σ' P := by
  subst hk ht
  exact IsPadicRankLPolynomial.congr_equiv ((reindexRflEquiv π).symm.trans φ)
    ((reindexRflEquiv σ).symm.trans φ')

section Factors

variable (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : letI := F.canonicalTopologicalData.topology; letI := borel F.Carrier
    AdditiveHaarMeasure F.Carrier)

/-- For irreducible essentially square-integrable representations, the JPSS epsilon
factor of the pair is its epsilon factor through Langlands data. -/
theorem isLanglandsPairEpsilonFactor_of_squareIntegrable {r t : ℕ}
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (r + 1) F.Carrier)}
    {δ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uW} ℂ (GeneralLinear (t + 1) F.Carrier)}
    (hirr : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ.representation)
    (hesi : letI := F.canonicalTopologicalData.topology
      F.canonicalTopologicalData.IsEssentiallySquareIntegrable δ.representation)
    (hirr' : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ'.representation)
    (hesi' : letI := F.canonicalTopologicalData.topology
      F.canonicalTopologicalData.IsEssentiallySquareIntegrable δ'.representation)
    {e : ℂˣ × ℤ}
    (he : letI := F.canonicalTopologicalData.topology
      IsPadicRankEpsilonFactor F ψ ν δ.representation δ'.representation e) :
    IsLanglandsPairEpsilonFactor.{uF, uV, uW} F ψ ν δ δ' e := by
  let := F.canonicalTopologicalData.topology
  refine ⟨exists_isLanglandsQuotient_of_squareIntegrable (Nat.succ_pos r) hirr hesi,
    exists_isLanglandsQuotient_of_squareIntegrable (Nat.succ_pos t) hirr' hesi',
    fun d d' hd hd' => ?_⟩
  obtain ⟨h1, ⟨φ⟩⟩ := exists_singleBlock_of_isLanglandsQuotient d hesi hd
  obtain ⟨h1', ⟨φ'⟩⟩ := exists_singleBlock_of_isLanglandsQuotient d' hesi' hd'
  have hi : ∀ i : Fin d.shape.length, i ≠ d.shape.singleBlockIndex h1 → False :=
    fun i hi => hi (d.shape.eq_singleBlockIndex h1 i)
  have hj : ∀ j : Fin d'.shape.length, j ≠ d'.shape.singleBlockIndex h1' → False :=
    fun j hj => hj (d'.shape.eq_singleBlockIndex h1' j)
  refine ⟨fun _ _ => e, fun i j => ?_, ?_⟩
  · obtain rfl := d.shape.eq_singleBlockIndex h1 i
    obtain rfl := d'.shape.eq_singleBlockIndex h1' j
    exact (isPadicRankEpsilonFactor_reindex_iff (d.shape.singleBlock_size h1 _)
      (d'.shape.singleBlock_size h1' _) φ φ').mpr he
  · change e = (∏ _i : Fin d.shape.length, ∏ _j : Fin d'.shape.length, e.1,
      ∑ _i : Fin d.shape.length, ∑ _j : Fin d'.shape.length, e.2)
    rw [Fintype.prod_eq_single (d.shape.singleBlockIndex h1) (fun i hi' => (hi i hi').elim),
      Fintype.prod_eq_single (d'.shape.singleBlockIndex h1') (fun j hj' => (hj j hj').elim),
      Fintype.sum_eq_single (d.shape.singleBlockIndex h1) (fun i hi' => (hi i hi').elim),
      Fintype.sum_eq_single (d'.shape.singleBlockIndex h1') (fun j hj' => (hj j hj').elim)]

end Factors

/-- For irreducible essentially square-integrable representations, the L-polynomial
of the pair through tempered Langlands data exists and is the JPSS L-polynomial of
the pair. -/
theorem exists_isLanglandsPairLPolynomial_of_squareIntegrable
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ) {r t : ℕ}
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (r + 1) F.Carrier)}
    {δ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uW} ℂ (GeneralLinear (t + 1) F.Carrier)}
    (hirr : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ.representation)
    (hesi : letI := F.canonicalTopologicalData.topology
      F.canonicalTopologicalData.IsEssentiallySquareIntegrable δ.representation)
    (hirr' : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ'.representation)
    (hesi' : letI := F.canonicalTopologicalData.topology
      F.canonicalTopologicalData.IsEssentiallySquareIntegrable δ'.representation) :
    ∃ P : Polynomial ℂ, IsLanglandsPairLPolynomial.{uF, uV, uW} F ψ ν.val δ δ' P ∧
      (letI := F.canonicalTopologicalData.topology;
        IsPadicRankLPolynomial F ψ ν.val δ.representation δ'.representation P) := by
  let := F.canonicalTopologicalData.topology
  obtain ⟨d, hd⟩ := exists_isLanglandsQuotient_of_squareIntegrable.{uF, uV}
    (Nat.succ_pos r) hirr hesi
  obtain ⟨d', hd'⟩ := exists_isLanglandsQuotient_of_squareIntegrable.{uF, uW}
    (Nat.succ_pos t) hirr' hesi'
  obtain ⟨P, Q, hP, hQ, hPQ⟩ :=
    squareIntegrableDataLFactor.{uF, uV, uW} p F ψ ν r t d d' δ δ' hd hd'
  obtain ⟨h1, ⟨φ⟩⟩ := exists_singleBlock_of_isLanglandsQuotient d hesi hd
  obtain ⟨h1', ⟨φ'⟩⟩ := exists_singleBlock_of_isLanglandsQuotient d' hesi' hd'
  have hi : ∀ i : Fin d.shape.length, i ≠ d.shape.singleBlockIndex h1 → False :=
    fun i hi => hi (d.shape.eq_singleBlockIndex h1 i)
  have hj : ∀ j : Fin d'.shape.length, j ≠ d'.shape.singleBlockIndex h1' → False :=
    fun j hj => hj (d'.shape.eq_singleBlockIndex h1' j)
  have hPQ' : P = Q (d.shape.singleBlockIndex h1) (d'.shape.singleBlockIndex h1') := by
    rw [hPQ, Fintype.prod_eq_single (d.shape.singleBlockIndex h1)
        (fun i hi' => (hi i hi').elim),
      Fintype.prod_eq_single (d'.shape.singleBlockIndex h1') (fun j hj' => (hj j hj').elim)]
  refine ⟨P, hP, ?_⟩
  rw [hPQ']
  exact (isPadicRankLPolynomial_reindex_iff (d.shape.singleBlock_size h1 _)
    (d'.shape.singleBlock_size h1' _) φ φ').mp (hQ _ _)

end Langlands.NormalizedIntertwining
