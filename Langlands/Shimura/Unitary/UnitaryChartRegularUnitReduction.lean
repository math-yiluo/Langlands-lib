import Langlands.BaseChange.TwistedOrbitalEquiv
import Langlands.Shimura.Unitary.UnitaryChartAssociatedMeasures
import Langlands.Shimura.Unitary.UnitaryChartConjugacy
import Langlands.Shimura.Unitary.UnitaryChartRegularUnitReductionStatement

/-! # Reduction of the regular unit fundamental lemma on unitary charts -/

noncomputable section

open NumberField MeasureTheory
open scoped BigOperators CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.UnitaryFundamentalLemma

open BaseChange KottwitzLocal KottwitzUnramified TraceFormula QuotientIntegration
open CentralSimpleUnitaryData (unitaryLevel)

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Transport

variable {G G' : Type*} [Group G] [Group G']
  [TopologicalSpace G] [TopologicalSpace G']
  (e : G ≃ₜ* G') {θ : G →* G} {θ' : G' →* G'}
  (he : ∀ x, e (θ x) = θ' (e x))
  {X : Set G} {X' : Set G'} (hX : ∀ x, x ∈ X ↔ e x ∈ X')

include he in
private theorem twistedConjugate_equiv_iff (x y : G) :
    IsTwistedConjugate ⊤ θ' (e x) (e y) ↔ IsTwistedConjugate ⊤ θ x y := by
  simp only [IsTwistedConjugate, Subgroup.mem_top, true_and]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨e.symm g, e.injective ?_⟩
    simpa only [map_mul, map_inv, he, e.apply_symm_apply] using hg
  · rintro ⟨g, hg⟩
    exact ⟨e g, by simpa only [map_mul, map_inv, he] using congrArg e hg⟩

include he in
private theorem intertwines_symm (y : G') : e.symm (θ' y) = θ (e.symm y) := by
  apply e.injective
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

include hX in
private theorem mem_symm_iff (y : G') : y ∈ X' ↔ e.symm y ∈ X := by
  simpa only [e.apply_symm_apply] using (hX (e.symm y)).symm

private def mapRepresentatives (r : ConjugacyRepresentatives θ X) :
    ConjugacyRepresentatives θ' X' := by
  let eX : X ≃ X' := e.toEquiv.subtypeEquiv hX
  refine ⟨r.count, fun i => eX (r.rep i), ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := eX.surjective y
    obtain ⟨i, hi⟩ := r.covers x
    exact ⟨i, (twistedConjugate_equiv_iff e he (r.rep i) x).2 hi⟩
  · intro i j hij
    exact r.distinct i j ((twistedConjugate_equiv_iff e he (r.rep i) (r.rep j)).1 hij)

variable [IsTopologicalGroup G] [IsTopologicalGroup G']
  [MeasurableSpace G] [MeasurableSpace G'] [BorelSpace G] [BorelSpace G']
  {mu : Measure G}

private def mapOrbitalMeasures (o : RegularOrbitalMeasures θ mu X) :
    RegularOrbitalMeasures θ' (Measure.map e mu) X' := by
  let eX : X ≃ X' := e.toEquiv.subtypeEquiv hX
  let centralizer := Equiv.piCongrLeft
    (fun y : X' => Measure (twistedCentralizer θ' y.val)) eX
    (fun x => Measure.map (twistedCentralizerEquiv e θ θ' he x.val) (o.centralizer x))
  let quotient := Equiv.piCongrLeft
    (fun y : X' => Measure (LeftQuotient (twistedCentralizer θ' y.val))) eX
    (fun x => Measure.map (twistedOrbitQuotientEquiv e θ θ' he x.val) (o.quotient x))
  refine ⟨centralizer, quotient, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := eX.surjective y
    dsimp only [centralizer]
    rw [Equiv.piCongrLeft_apply_apply]
    let := o.haar x
    exact (twistedCentralizerEquiv e θ θ' he x.val).isHaarMeasure_map _
  · intro y
    obtain ⟨x, rfl⟩ := eX.surjective y
    dsimp only [centralizer]
    rw [Equiv.piCongrLeft_apply_apply]
    let := o.rightInvariant x
    exact isMulRightInvariant_map (twistedCentralizerEquiv e θ θ' he x.val) _
  · intro y
    obtain ⟨x, rfl⟩ := eX.surjective y
    let := o.rightInvariant x
    simp only [centralizer, quotient, Equiv.piCongrLeft_apply_apply]
    exact isCompatible_map_twistedOrbit e θ θ' he x.val mu (o.centralizer x) (o.quotient x)
      (o.compatible x)

private theorem mapOrbitalMeasures_centralizer
    (o : RegularOrbitalMeasures θ mu X) (x : X) :
    (mapOrbitalMeasures e he hX o).centralizer (e.toEquiv.subtypeEquiv hX x) =
      Measure.map (twistedCentralizerEquiv e θ θ' he x.val) (o.centralizer x) :=
  Equiv.piCongrLeft_apply_apply _ _ _ _

private theorem integrable_and_orbitalIntegral_transport
    (o : RegularOrbitalMeasures θ mu X) (x : X) (f : G' → ℂ) :
    let o' := mapOrbitalMeasures e he hX o
    let y := e.toEquiv.subtypeEquiv hX x
    (Integrable (twistedOrbitFunction θ' y.val f) (o'.quotient y) ↔
      Integrable (twistedOrbitFunction θ x.val (f ∘ e)) (o.quotient x)) ∧
      twistedOrbitalIntegral θ' y.val (o'.quotient y) f =
        twistedOrbitalIntegral θ x.val (o.quotient x) (f ∘ e) := by
  have hquotient :
      (mapOrbitalMeasures e he hX o).quotient (e.toEquiv.subtypeEquiv hX x) =
        Measure.map (twistedOrbitQuotientEquiv e θ θ' he x.val) (o.quotient x) :=
    Equiv.piCongrLeft_apply_apply _ _ _ _
  dsimp only
  rw [hquotient]
  exact integrable_and_twistedOrbitalIntegral_map_equiv e θ θ' he x.val (o.quotient x) f

omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
private theorem map_level_measure (J : Subgroup G) (J' : CompactOpenLevel G')
    (hJ : ∀ x, x ∈ J ↔ e x ∈ J'.subgroup) :
    Measure.map e mu (J'.subgroup : Set G') = mu (J : Set G) := by
  have hmeas : MeasurableSet (J'.subgroup : Set G') := J'.openSubgroup.isOpen.measurableSet
  rw [Measure.map_apply (f := ⇑e) e.continuous.measurable hmeas]
  exact congrArg (fun s => mu s) (Set.ext fun x => (hJ x).symm)

end Transport

private theorem indicator_comp_equiv {G G' : Type*} [Group G] [Group G']
    (e : G → G') (J : Subgroup G) (J' : Subgroup G')
    (hJ : ∀ x, x ∈ J ↔ e x ∈ J') :
    Set.indicator (J' : Set G') (fun _ => (1 : ℂ)) ∘ e =
      Set.indicator (J : Set G) (fun _ => (1 : ℂ)) := by
  classical
  funext x
  simp only [Function.comp_apply, Set.indicator_apply, SetLike.mem_coe, ← hJ x]

private theorem complexHeckeFunction_one {G : Type*} [Group G] (J : Subgroup G) :
    complexHeckeFunction (1 : LevelHecke.LevelHeckeAlgebra ℚ J) =
      Set.indicator (J : Set G) (fun _ => (1 : ℂ)) := by
  classical
  funext x
  have hx : ((1 : G) : G ⧸ J) = (x : G ⧸ J) ↔ x ∈ J := by
    rw [QuotientGroup.eq, inv_one, one_mul]
  simp only [complexHeckeFunction, LevelHecke.LevelHeckeAlgebra.one_def, LevelHecke.unitElement_coe,
    Finsupp.single_apply, Set.indicator_apply, SetLike.mem_coe]
  by_cases hxJ : x ∈ J <;> simp [hx, hxJ]

private theorem map_map_eq_of_comp_eq {A B C D : Type*}
    [Group A] [Group B] [Group C] [Group D]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    [BorelSpace A] [BorelSpace B] [BorelSpace C] [BorelSpace D]
    (f : A ≃ₜ* B) (g : B ≃ₜ* D) (f' : A ≃ₜ* C) (g' : C ≃ₜ* D)
    (h : g ∘ f = g' ∘ f') (mu : Measure A) :
    Measure.map g (Measure.map f mu) = Measure.map g' (Measure.map f' mu) := by
  rw [Measure.map_map (f := ⇑f) (g := ⇑g) g.continuous.measurable f.continuous.measurable,
    Measure.map_map (f := ⇑f') (g := ⇑g') g'.continuous.measurable f'.continuous.measurable, h]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 2000000 in
/-- The local regular unit fundamental lemma implies unit orbital matching on every
unramified chart of a central simple unitary datum. -/
theorem unitaryRegularUnitFundamentalLemma_of_core : UnitaryChartRegularUnitReduction := by
  classical
  intro hcore E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n D p _ c hp gamma hreg
  let T := chartUnitaryDatum c hp
  let eG : UnitaryPoints p D ≃ₜ* T.G := chartDatumUnitaryEquiv c hp
  let eH : LinearPoints K n p ≃ₜ* T.H := (chartDatumLinearEquiv c hp).symm
  let idG := MonoidHom.id (UnitaryPoints p D)
  let idT := MonoidHom.id T.G
  let twist := T.twist.toMonoidHom
  let X : Set (UnitaryPoints p D) := {x | IsUnitaryStablyConjugate gamma x}
  let Y : Set (LinearPoints K n p) := {x | IsUnitaryNormOf c gamma x}
  let X' : Set T.G := {x | ∃ h : T.H, MulAut.conj h (eG gamma).val = x.val}
  let Y' : Set T.H := {x | ∃ h : T.H, MulAut.conj h (eG gamma).val = T.norm x}
  have heG (x) : eG (idG x) = idT (eG x) := rfl
  have heH (x) : eH (chartTwist c x) = twist (eH x) :=
    (chartDatumLinearEquiv_twist c hp (eH x)).symm
  have hX (x) : x ∈ X ↔ eG x ∈ X' :=
    isUnitaryStablyConjugate_iff_datumConjugate c hreg hp x
  have hY (x) : x ∈ Y ↔ eH x ∈ Y' :=
    isUnitaryNormOf_iff_datumConjugate c hreg hp x
  have hreg' : T.IsRegularSemisimple (eG gamma).val :=
    (chartDatumUnitaryEquiv_regular_iff c hp gamma).1 hreg
  obtain ⟨rGExists, rHExists, hmatch⟩ := hcore n T (eG gamma) hreg'
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r⟩ := rGExists
    exact ⟨mapRepresentatives eG.symm (intertwines_symm eG heG) (mem_symm_iff eG hX) r⟩
  · obtain ⟨r⟩ := rHExists
    exact ⟨mapRepresentatives eH.symm (intertwines_symm eH heH) (mem_symm_iff eH hY) r⟩
  · intro rF rU mF mU hmF hmU hrF hrU hvolF hvolU oF oU V hassocF hassocU
    let rG := mapRepresentatives eG heG hX rF
    let rH := mapRepresentatives eH heH hY rU
    let oG := mapOrbitalMeasures eG heG hX oF
    let oH := mapOrbitalMeasures eH heH hY oU
    have hKG (x) : x ∈ unitaryLevel c ↔ eG x ∈ T.KG.subgroup :=
      chartDatumUnitaryEquiv_mem_KG c hp x
    have hKH (x) : x ∈ linearLevel K n p ↔ eH x ∈ T.KH.subgroup :=
      (chartDatumLinearEquiv_mem_KH c hp (eH x)).symm
    obtain ⟨nu, hnu, hunitary, hlinear⟩ := exists_transportedHaar_of_regular c gamma hreg V
    let eC := twistedCentralizerEquiv eG idG idT heG gamma
    let nu' : Measure (T.centralizer (eG gamma)) := Measure.map eC nu
    have hnu' : nu'.IsHaarMeasure := by
      let : nu.IsHaarMeasure := hnu.1
      exact eC.isHaarMeasure_map _
    have hcentralizerG (i : Fin rG.count) :
        ∃ (h : T.H) (hh : MulAut.conj h (eG gamma).val = (rG.rep i).val.val),
          oG.centralizer (rG.rep i) = Measure.map (T.centralizerConj hreg' h hh) nu' := by
      let x : X := rF.rep i
      obtain ⟨⟨h, hh⟩, htransport⟩ := hunitary x.val x.property
      obtain ⟨ex, hex, _, _, hmeasure⟩ := htransport h hh
      have hh' : MulAut.conj h (eG gamma).val = (eG x.val).val := hh
      let ey := twistedCentralizerEquiv eG idG idT heG x.val
      let conj := T.centralizerConj hreg' h hh'
      have hcomp : (ey ∘ ex) = (conj ∘ eC) := by
        funext z
        apply Subtype.ext
        apply Subtype.ext
        exact hex z
      refine ⟨h, hh', ?_⟩
      change oG.centralizer (eG.toEquiv.subtypeEquiv hX x) = Measure.map conj (Measure.map eC nu)
      have himage : oG.centralizer (eG.toEquiv.subtypeEquiv hX x) =
          Measure.map ey (oF.centralizer x) := mapOrbitalMeasures_centralizer eG heG hX oF x
      have hassoc : oF.centralizer x = Measure.map ex nu := hmeasure _ (hassocF i)
      have hpushed := map_map_eq_of_comp_eq ex ey eC conj hcomp nu
      exact himage.trans ((congrArg (Measure.map ⇑ey) hassoc).trans hpushed)
    have hcentralizerH (i : Fin rH.count) :
        ∃ (h : T.H) (hh : MulAut.conj h (eG gamma).val = T.norm (rH.rep i).val),
          oH.centralizer (rH.rep i) = Measure.map (T.twistedCentralizerConj hreg' h hh) nu' := by
      let x : Y := rU.rep i
      obtain ⟨⟨h, hh⟩, htransport⟩ := hlinear x.val x.property
      obtain ⟨ex, hex, _, hmeasure⟩ := htransport h hh
      have hxnorm : T.norm (eH x.val) = twistedNorm c x.val :=
        chartDatumLinearEquiv_norm c hp (eH x.val)
      have hh' : MulAut.conj h (eG gamma).val = T.norm (eH x.val) := hh.trans hxnorm.symm
      let ey := twistedCentralizerEquiv eH (chartTwist c) twist heH x.val
      let conj := T.twistedCentralizerConj hreg' h hh'
      have hcomp : (ey ∘ ex) = (conj ∘ eC) := by
        funext z
        apply Subtype.ext
        exact hex z
      refine ⟨h, hh', ?_⟩
      change oH.centralizer (eH.toEquiv.subtypeEquiv hY x) = Measure.map conj (Measure.map eC nu)
      have himage : oH.centralizer (eH.toEquiv.subtypeEquiv hY x) =
          Measure.map ey (oU.centralizer x) := mapOrbitalMeasures_centralizer eH heH hY oU x
      have hassoc : oU.centralizer x = Measure.map ex nu := hmeasure _ (hassocU i)
      have hpushed := map_map_eq_of_comp_eq ex ey eC conj hcomp nu
      exact himage.trans ((congrArg (Measure.map ⇑ey) hassoc).trans hpushed)
    let : mF.IsHaarMeasure := hmF
    let : mU.IsHaarMeasure := hmU
    let : mF.IsMulRightInvariant := hrF
    let : mU.IsMulRightInvariant := hrU
    obtain ⟨hintG, hintH, hsum⟩ :=
      hmatch rG rH (Measure.map eG mF) (Measure.map eH mU)
        (eG.isHaarMeasure_map mF) (eH.isHaarMeasure_map mU)
        (isMulRightInvariant_map eG mF) (isMulRightInvariant_map eH mU)
        ((map_level_measure eG (unitaryLevel c) T.KG hKG).trans hvolF)
        ((map_level_measure eH (linearLevel K n p) T.KH hKH).trans hvolU)
        oG oH nu' hnu' hcentralizerG hcentralizerH
    let fG := Set.indicator (T.KG.subgroup : Set T.G) (fun _ => (1 : ℂ))
    let fH := Set.indicator (T.KH.subgroup : Set T.H) (fun _ => (1 : ℂ))
    let fF := complexHeckeFunction (J := unitaryLevel c) 1
    let fU := complexHeckeFunction (J := linearLevel K n p) 1
    have hfG : fG ∘ eG = fF :=
      (indicator_comp_equiv eG _ _ hKG).trans (complexHeckeFunction_one _).symm
    have hfH : fH ∘ eH = fU :=
      (indicator_comp_equiv eH _ _ hKH).trans (complexHeckeFunction_one _).symm
    have htransportG i := integrable_and_orbitalIntegral_transport eG heG hX oF (rF.rep i) fG
    have htransportH i := integrable_and_orbitalIntegral_transport eH heH hY oU (rU.rep i) fH
    have hsum' : rF.signedOrbitalIntegral oF (fun _ => 1) fF =
        rU.signedOrbitalIntegral oU (fun _ => 1) fU := by
      simp only [ConjugacyRepresentatives.signedOrbitalIntegral, one_mul]
      simp only [← hfG, ← hfH]
      exact
        (Finset.sum_congr rfl fun i _ => (htransportG i).2.symm).trans
          (hsum.trans (Finset.sum_congr rfl fun i _ => (htransportH i).2))
    refine ⟨fun i => ?_, fun i => ?_, hsum', ?_⟩
    · change Integrable (twistedOrbitFunction idG (rF.rep i).val fF) (oF.quotient (rF.rep i))
      rw [← hfG]
      exact (htransportG i).1.mp (hintG i)
    · change Integrable (twistedOrbitFunction (chartTwist c) (rU.rep i).val fU)
        (oU.quotient (rU.rep i))
      rw [← hfH]
      exact (htransportH i).1.mp (hintH i)
    · intro hnot
      change rF.signedOrbitalIntegral oF (fun _ => 1) fF = 0
      rw [hsum']
      exact Finset.sum_eq_zero fun i _ => (hnot ⟨(rU.rep i).val, (rU.rep i).property⟩).elim

end Langlands.Shimura.UnitaryFundamentalLemma
