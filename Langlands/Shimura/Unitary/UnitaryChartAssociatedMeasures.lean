import Langlands.Shimura.Unitary.UnitaryChartCayleyVolume
import Langlands.Shimura.Unitary.UnitaryChartTangentDeterminant

/-! # Uniqueness and conjugation transport of associated Haar measures -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure TopologicalSpace Topology
open scoped TensorProduct ENNReal CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.UnitaryFundamentalLemma

open Langlands.BaseChange KottwitzLocal KottwitzUnramified TraceFormula

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}
  {gamma : UnitaryPoints p D}

local notation "F₀" => BaseField p
local notation "B" => (F₀ ⊗[ℚ] A)
local notation "Bbar" => (PadicAlgCl p ⊗[ℚ] A)
local notation "refBox" => cayleyBox (UnitaryCentralizer gamma) (unitaryUnit p D)

private theorem geometricUnit_conj {k u v : Bˣ} (h : MulAut.conj k u = v) :
    MulAut.conj (geometricUnit A p k) (geometricUnit A p u) = geometricUnit A p v := by
  simpa only [MulAut.conj_apply, map_mul, map_inv] using congrArg (geometricUnit A p) h

private theorem associatedHaar_transport
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    (hreg : ∀ w, ((chartUnit c gamma).val w).charpoly.Separable)
    (V : UnitaryTangentVolume gamma)
    (nu : Measure (UnitaryCentralizer gamma)) [nu.IsHaarMeasure]
    (hvol : ∃ m₀ : ℕ, ∀ m ≥ m₀, nu (refBox V.basis m) =
      (V.scale : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (m * V.dimension))
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] {twist : G →* G} {unit : G →* Bˣ} {tangent : B → Prop} {x : G}
    {y : Bbarˣ} {k : Bˣ}
    (e : UnitaryCentralizer gamma ≃ₜ* twistedCentralizer twist x)
    (he : ∀ a, unit (e a).val = MulAut.conj k (unitaryUnit p D a.val))
    (hk : MulAut.conj (geometricUnit A p k) (geometricUnit A p (unitaryUnit p D gamma)) = y)
    (htan : ∀ z, tangent (unitConjugationAlgEquiv (F := F₀) k z) ↔
      IsUnitaryTangent p D (unitaryUnit p D gamma) z) :
    V.IsAssociatedHaar twist unit tangent x y (Measure.map e nu) ∧
      ∀ mu, V.IsAssociatedHaar twist unit tangent x y mu → mu = Measure.map e nu := by
  classical
  let T := unitConjugationAlgEquiv (F := F₀) k
  let f := e.toHomeomorph.toMeasurableEquiv
  let g := geometricUnit A p k
  have hg : g⁻¹ * y * g = geometricUnit A p (unitaryUnit p D gamma) := by
    rw [← hk, MulAut.conj_apply]
    change g⁻¹ * (g * geometricUnit A p (unitaryUnit p D gamma) * g⁻¹) * g = _
    group
  have hpre (b : Fin V.dimension → B) (m : ℕ) :
      e ⁻¹' cayleyBox (twistedCentralizer twist x) unit (fun i => T (b i)) m = refBox b m :=
    preimage_cayleyBox_conjugation e k he b m
  constructor
  · have hmap : (Measure.map e nu).IsHaarMeasure := e.isHaarMeasure_map nu
    have hcomm (a b : twistedCentralizer twist x) : Commute a b := by
      obtain ⟨a₀, rfl⟩ := e.surjective a
      obtain ⟨b₀, rfl⟩ := e.surjective b
      exact (unitaryCentralizer_commute c hreg a₀ b₀).map e.toMulEquiv
    have hright : (Measure.map e nu).IsMulRightInvariant := by
      constructor
      intro a
      rw [show (· * a) = (a * ·) from funext fun b => (hcomm b a).eq, map_mul_left_eq_self]
    obtain ⟨eid, heid⟩ := exists_typeIdempotent (p := p) (D := D)
    obtain ⟨m₀, hm₀⟩ := hvol
    refine ⟨hmap, hright, eid, heid, g, hg, fun i => T (V.basis i),
      (tangentBasis_map_iff T.toLinearEquiv htan V.basis).mpr V.basis_spec,
      ⟨1, Matrix.det_one, ?_⟩, m₀, ?_⟩
    · intro i
      rw [typeTransport_conjugation c hreg hk hg eid (V.basis_spec.1 i)]
      simp [Matrix.one_apply, ite_smul]
    · intro m hm
      rw [show Measure.map e nu = Measure.map f nu from rfl, MeasurableEquiv.map_apply]
      exact (congrArg nu (hpre V.basis m)).trans (hm₀ m hm)
  · rintro mu ⟨hmu, _, eid, heid, g', hg', b, hb, ⟨M, hM, hgeom⟩, m₁, hm₁⟩
    let : T2Space (UnitaryCentralizer gamma) := unitaryCentralizer_t2Space gamma
    let : LocallyCompactSpace (UnitaryCentralizer gamma) := unitaryCentralizer_locallyCompactSpace gamma
    let : SecondCountableTopology (UnitaryCentralizer gamma) :=
      unitaryCentralizer_secondCountableTopology gamma
    let mu₀ := Measure.map e.symm mu
    have hmu₀ : mu₀.IsHaarMeasure := e.symm.isHaarMeasure_map mu
    obtain ⟨P, hP, hbP⟩ := exists_det_eq_one_chartTangent c hreg V hk hg' htan heid hb hM hgeom
    let b₀ (i : Fin V.dimension) := ∑ j, P j i • V.basis j
    have hb₀ : b = fun i => T (b₀ i) := by
      funext i
      rw [hbP i]
      simp only [b₀, _root_.map_sum, map_smul]
      rfl
    have hpre₀ (m : ℕ) : e ⁻¹' cayleyBox (twistedCentralizer twist x) unit b m = refBox b₀ m := by
      rw [hb₀]
      exact hpre b₀ m
    obtain ⟨m₂, hm₂⟩ := exists_unitaryCayleyBox_measure_eq_of_det_eq_one
      c hreg V.basis_spec P hP mu₀
    obtain ⟨m₃, hm₃⟩ := exists_unitaryCayleyBox_compact_nhds c hreg V.basis_spec
    obtain ⟨m₀, hm₀⟩ := hvol
    let m := max (max m₀ m₁) (max m₂ m₃)
    have hmass : mu₀ (refBox V.basis m) = nu (refBox V.basis m) := by
      calc
        mu₀ (refBox V.basis m) = mu₀ (refBox b₀ m) := (hm₂ m (by dsimp [m]; omega)).symm
        _ = mu (cayleyBox (twistedCentralizer twist x) unit b m) := by
          rw [← hpre₀ m, show mu₀ = Measure.map f.symm mu from rfl, MeasurableEquiv.map_apply]
          congr 1
          ext a
          simp only [Set.mem_preimage]
          rw [show f.symm a = e.symm a from rfl, e.apply_symm_apply]
        _ = nu (refBox V.basis m) :=
          (hm₁ m (by dsimp [m]; omega)).trans (hm₀ m (by dsimp [m]; omega)).symm
    obtain ⟨hC, hn⟩ := hm₃ m (by dsimp [m]; omega)
    let C : PositiveCompacts (UnitaryCentralizer gamma) :=
      ⟨⟨refBox V.basis m, hC⟩, ⟨1, mem_interior_iff_mem_nhds.mpr hn⟩⟩
    have hback : mu₀ = nu := by
      calc
        mu₀ = mu₀ (C : Set _) • haarMeasure C := haarMeasure_unique mu₀ C
        _ = nu (C : Set _) • haarMeasure C := by rw [show mu₀ (C : Set _) = nu C from hmass]
        _ = nu := (haarMeasure_unique nu C).symm
    calc
      mu = Measure.map e mu₀ := by
        change mu = Measure.map e (Measure.map e.symm mu)
        have he' : Measurable e := e.continuous.measurable
        have he_symm : Measurable e.symm := e.symm.continuous.measurable
        rw [Measure.map_map he' he_symm,
          show (e ∘ e.symm) = id from funext e.apply_symm_apply, Measure.map_id]
      _ = Measure.map e nu := by rw [hback]

variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

/-- A single reference Haar measure gives the associated measures by every chart
conjugation, both to ordinary points and to twisted norms. -/
theorem exists_transportedHaar_of_regular : ExistsTransportedHaarOfRegular c := by
  intro gamma hreg V
  obtain ⟨nu, hnu, hvol⟩ := exists_unitaryHaar_with_cayleyBox_measure
    c hreg V.basis_spec V.scale V.scale_pos
  have href : V.AssociatedUnitaryHaar gamma nu := by
    have h := (associatedHaar_transport c hreg V nu hvol
      (unit := unitaryUnit p D) (tangent := IsUnitaryTangent p D (unitaryUnit p D gamma))
      (e := ContinuousMulEquiv.refl (UnitaryCentralizer gamma)) (k := 1)
      (y := geometricUnit A p (unitaryUnit p D gamma))
      (fun a => by simp)
      (by simp)
      (fun z => by simp [unitConjugationAlgEquiv_apply])).1
    change V.AssociatedUnitaryHaar gamma (Measure.map id nu) at h
    simpa only [Measure.map_id] using h
  refine ⟨nu, href, ?_, ?_⟩
  · intro x hx
    have hex : ∃ h : LinearPoints K n p, h * chartUnit c gamma * h⁻¹ = chartUnit c x :=
      exists_chart_conjugator c hreg (by
        simpa only [linearUnit_chartUnit, IsUnitaryStablyConjugate] using hx)
    refine ⟨hex, fun h hh => ?_⟩
    obtain ⟨e, he⟩ := exists_unitaryCentralizer_conj c hreg hh
    have hu (a : UnitaryCentralizer gamma) :
        unitaryUnit p D (e a).val = MulAut.conj (linearUnit c h) (unitaryUnit p D a.val) := by
      simpa only [map_mul, map_inv, linearUnit_chartUnit, MulAut.conj_apply] using
        congrArg (linearUnit c) (he a)
    exact ⟨e, he, (chartUnit_isEmbedding c).comp IsEmbedding.subtypeVal,
      associatedHaar_transport c hreg V nu hvol e hu
        (geometricUnit_conj (chartConjugation_unit c hh))
        (unitaryTangent_conjugation_iff c hreg hh)⟩
  · intro delta hdelta
    refine ⟨exists_chart_conjugator c hreg hdelta, fun h hh => ?_⟩
    obtain ⟨e, he⟩ := exists_twistedCentralizer_conj c hreg hh
    have hu (a : UnitaryCentralizer gamma) :
        linearUnit c (e a).val = MulAut.conj (linearUnit c h) (unitaryUnit p D a.val) := by
      simpa only [map_mul, map_inv, linearUnit_chartUnit, MulAut.conj_apply] using
        congrArg (linearUnit c) (he a)
    have hv : MulAut.conj (linearUnit c h) (unitaryUnit p D gamma) =
        linearUnit c (twistedNorm c delta) := by
      simpa only [map_mul, map_inv, linearUnit_chartUnit, MulAut.conj_apply] using
        congrArg (linearUnit c) hh
    exact ⟨e, he, associatedHaar_transport c hreg V nu hvol e hu
      (geometricUnit_conj hv) (twistedTangent_conjugation_iff c hreg hh)⟩

/-- The associated Haar measure on an ordinary centralizer in the regular stable class
is unique. -/
theorem associatedUnitaryHaar_unique : AssociatedUnitaryHaarUnique c := by
  intro gamma hreg V x hx mu mu' hmu hmu'
  obtain ⟨_, _, htransport, _⟩ := exists_transportedHaar_of_regular c gamma hreg V
  obtain ⟨⟨h, hh⟩, hall⟩ := htransport x hx
  obtain ⟨_, _, _, _, huniq⟩ := hall h hh
  exact (huniq mu hmu).trans (huniq mu' hmu').symm

/-- The associated Haar measure on the twisted centralizer of a point with regular norm
is unique. -/
theorem associatedLinearHaar_unique : AssociatedLinearHaarUnique c := by
  intro gamma hreg V delta hdelta mu mu' hmu hmu'
  obtain ⟨_, _, _, htransport⟩ := exists_transportedHaar_of_regular c gamma hreg V
  obtain ⟨⟨h, hh⟩, hall⟩ := htransport delta hdelta
  obtain ⟨_, _, _, huniq⟩ := hall h hh
  exact (huniq mu hmu).trans (huniq mu' hmu').symm

end Langlands.Shimura.UnitaryFundamentalLemma
