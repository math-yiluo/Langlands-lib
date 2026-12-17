import Langlands.Covering.KazhdanPatterson.KPTraceTensorRemoval
import Langlands.Covering.KazhdanPatterson.KPTraceSelectedTest
import Langlands.Covering.KazhdanPatterson.KPTracePlaceDeterminant
import Langlands.Representation.Filtration.CentralEigenspaceSplitting
import Langlands.Representation.Twist.SubquotientProof

/-! # Simultaneous removal for the selected auxiliary factors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory GeneralLinear HarmonicAnalysis HarmonicAnalysis.Distribution
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

namespace KPTracePlace
variable {r n : ℕ} [NeZero n] {c : ℤ} {p : KPTracePlace r n c}

/-- Neither the determinant-twisted linear weight nor any genuine term changes. -/
theorem Removal.weights {U : Set p.Lin} (h : p.Removal U) {x : p.Test} (hx : p.IntegralPair x) :
    (∀ s : p.TwistedModel, p.twistedLinear s (h.cut x) = p.twistedLinear s x) ∧
    ∀ d : p.Term, p.cover d (h.cut x) = p.cover d x := by
  obtain ⟨_,_,hv,hw,_⟩ := hx
  constructor
  · intro s
    have hi := (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv s.equiv).mp
      ((Langlands.isIrreducible_twist_iff _ _).mpr p.hi)
    exact congrArg (p.factor * ·) (h.linear_trace x hv hw p.μ _ s.τ.representation s.ha hi)
  · intro d
    exact h.cover_trace x hv hw p.ν _ d.L.obj.representation d.ha d.L.property

theorem Removal.scaled_linear_apply {U : Set p.Lin} (h : p.Removal U) (x : p.Test) (a : ℂ)
    (g : p.Lin) : a * (h.cut x).1 g = if g ^ n ∈ U then 0 else a * x.1 g := by
  rw [h.linear_apply]
  split <;> simp

theorem Removal.projected_apply {U : Set p.Lin} (h : p.Removal U) (x : p.Test) (y : p.E) :
    kpTraceProjectedFactor (inl p.G) p.ε.val (h.cut x).2 y =
    if projection p.G y ∈ U then 0 else kpTraceProjectedFactor (inl p.G) p.ε.val x.2 y := by
  simp only [kpTraceProjectedFactor, antiGenuineProjection_apply, h.cover_apply, map_mul,
    projection_inl, one_mul]
  split <;> simp

theorem scaled_supercusp (a b : ℝ≥0) {x : p.Test}
    (hx : IsGLSupercuspForm x.1 ∧ IsCoverSupercuspForm p.G x.2) :
    IsGLSupercuspForm ((a : ℂ) • (x.1 : p.Lin → ℂ)) ∧
      IsCoverSupercuspForm p.G ((b : ℂ) •
        (kpTraceProjectedFactor (inl p.G) p.ε.val x.2 : p.E → ℂ)) := by
  have h := kpTraceProjectedFactor_supercusp p.G p.D p.hn rfl p.ε.val x.2 hx.2
  constructor
  · intro I hI μ hμ y z
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hx.1 I hI μ hμ, mul_zero]
  · intro I hI N hm hn μ hμ y z
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, h I hI N hm hn μ hμ, mul_zero]

end KPTracePlace

namespace KPTraceCoverData
open scoped KPTracePlace
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  {v : HeightOneSpectrum (𝓞 K)} (d : C.Component v)
set_option quotPrecheck false
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "D" => C.datum
local notation "B" => ((D).localCocycle (.inl v)).Extension
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "A" => C.tracePlace d

/-- Scaled factors in the coordinates of the restricted product. -/
def selectedLinear (a : ℝ≥0) (x : (A).Test) : G → ℂ := (a : ℂ) • (x.1 : G → ℂ)

def selectedCover (b : ℝ≥0) (x : (A).Test) : B → ℂ :=
  letI : TopologicalSpace (T).Extension := d.D.topology
  letI : IsTopologicalGroup (T).Extension := d.D.isTopologicalGroup
  letI : Fintype (rootsOfUnity n F) := (A).roots
  C.kpTraceSelectedFactor v b x.2

theorem selected_cut (a b : ℝ≥0) (x : (A).Test) {U : Set (A).Lin} (h : (A).Removal U) :
    (∀ g, C.selectedLinear d a (h.cut x) g = if g ^ n ∈ U then 0 else C.selectedLinear d a x g) ∧
    (∀ y, C.selectedCover d b (h.cut x) y = if y.right ∈ U then 0 else C.selectedCover d b x y) := by
  constructor
  · intro g
    exact h.scaled_linear_apply x (a : ℂ) g
  · intro y
    have he : projection (A).G (j y) = y.right :=
      WeilHilbertSymbol.kpTraceTwistedEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs v y
    have e := congrArg ((b : ℂ) * ·) (h.projected_apply x (j y))
    refine e.trans ?_
    by_cases hu : y.right ∈ U
    · rw [ite_eq_left hu, ite_eq_left (show projection (A).G (j y) ∈ U from he.symm ▸ hu)]
      exact mul_zero _
    · rw [ite_eq_right hu, ite_eq_right (show projection (A).G (j y) ∉ U from he.symm ▸ hu)]
      rfl

/-- Test conditions including matching of the two averages. The flag requests
the additional supercuspidality conditions at an uncut auxiliary place. -/
def SelectedAt [MeasurableSpace (Subgroup.center G)] [MeasurableSpace (Subgroup.center B)]
    (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center B))
    (ξ : Subgroup.center G →* ℂˣ) (η : Subgroup.center B →* ℂˣ) (a b : ℝ≥0)
    (P : Prop) (x : (A).Test) : Prop :=
  let f := C.selectedLinear d a x
  let u := C.selectedCover d b x
  C.SelectedTest v P False f (centerAverage m ξ f) u (centerAverage p η u)

private theorem selectedAt_of_match [MeasurableSpace (Subgroup.center G)]
    [MeasurableSpace (Subgroup.center B)] (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center B))
    (ξ : Subgroup.center G →* ℂˣ) (η : Subgroup.center B →* ℂˣ) (a b : ℝ≥0)
    (P : Prop) (x : (A).Test) (hs : P → IsGLSupercuspForm x.1 ∧ IsCoverSupercuspForm (A).G x.2)
    (hm : kpTraceFiniteMatch C v (centerAverage m ξ (C.selectedLinear d a x))
      (centerAverage p η (C.selectedCover d b x))) : C.SelectedAt d m p ξ η a b P x := by
  let := C.topology
  let : TopologicalSpace (T).Extension := d.D.topology
  let : IsTopologicalGroup (T).Extension := d.D.isTopologicalGroup
  let : Fintype (rootsOfUnity n F) := (A).roots
  have hj : IsHomeomorph j := C.isHomeomorph_twisted v d.D
  let u := kpTraceProjectedFactor (inl (A).G) (A).ε.val x.2
  have hi : Continuous (j).symm := ((Equiv.isHomeomorph_iff (j).toEquiv).mp hj).2
  let e : B ≃ₜ (A).E := { (j).toEquiv with continuous_toFun := hj.continuous, continuous_invFun := hi }
  refine ⟨⟨continuous_const.smul x.1.continuous, x.1.hasCompactSupport.comp_left (mul_zero (a : ℂ)),
    continuous_const.smul (u.continuous.comp e.continuous),
    (u.hasCompactSupport.comp_homeomorph e).comp_left (mul_zero (b : ℂ)),
    @kpTraceSelectedFactor_genuine K _ _ n r _ hζ c C v d.D.topology d.D.isTopologicalGroup
      (A).roots b x.2⟩, x.1.locallyConstant.comp (fun z => (a : ℂ) * z),
    (u.locallyConstant.comp_continuous e.continuous).comp (fun z => (b : ℂ) * z),
    hm,?_,False.elim⟩
  intro hP
  obtain ⟨hl,hc⟩ := KPTracePlace.scaled_supercusp (x := x) a b (hs hP)
  exact ⟨hl,d.D,(b : ℂ) • (u : (A).E → ℂ),rfl,hc⟩

local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val

/-- The scales depend on the measures and the component but work simultaneously
for all compatible characters and all matched pairs. -/
def FactorScales [MeasurableSpace (Subgroup.center G)] [MeasurableSpace (Subgroup.center B)]
    (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center B))
    (ν : Measure (Subgroup.center (A).E)) (a b : ℝ≥0) : Prop :=
  letI := C.topology
  ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ), Compat χ Ω →
    ∀ (ω : Fˣ →* ℂˣ) (ξ : Subgroup.center G →* ℂˣ) (η : Subgroup.center B →* ℂˣ),
    (∀ z, ω z = centralIdeleCharacter K χ (kpPlaceIdeleInclusion (.inl v) z)) →
    (∀ z, ξ (scalarCenterContinuousEquiv (Nat.succ_pos r) z) = ω z) →
    η.comp (Subgroup.centerCongr (j).symm).toMonoidHom = Ωᵥ Ω →
    ∀ (P : Prop) (x : (A).Test), (P → IsGLSupercuspForm x.1 ∧ IsCoverSupercuspForm (A).G x.2) →
    AreKPCentralAverageMatching (A).hn (A).K (A).H c (A).ε (A).μZ ν ω x.1 x.2 →
    C.SelectedAt d m p ξ η a b P x

set_option maxHeartbeats 2400000 in
theorem exists_factorScales [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    [MeasurableSpace (Subgroup.center B)] (m : Measure (Subgroup.center G))
    (p : Measure (Subgroup.center B)) [m.IsHaarMeasure]
    (ν : Measure (Subgroup.center (A).E)) [ν.IsHaarMeasure] :
    letI := C.topology
    letI := C.group
    ∀ [BorelSpace (Subgroup.center B)] [p.IsHaarMeasure],
    ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧ C.FactorScales d m p ν a b := by
  let := C.topology
  let := C.group
  intro _ _
  obtain ⟨_,_,_,ht,hsc,hlc,_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  have : T2Space B := ht _
  have : LocallyCompactSpace B := hlc _
  have : SecondCountableTopology B := hsc _
  let : TopologicalSpace (T).Extension := d.D.topology
  let : IsTopologicalGroup (T).Extension := d.D.isTopologicalGroup
  let : T2Space (T).Extension := d.D.t2Space
  let : Fintype (rootsOfUnity n F) := (A).roots
  let : MeasurableSpace Fˣ := borel _
  have : BorelSpace Fˣ := ⟨rfl⟩
  let : MeasurableSpace (Subgroup.center (T).Extension) := borel _
  have : BorelSpace (Subgroup.center (T).Extension) := ⟨rfl⟩
  let ν₀ : Measure (Subgroup.center (T).Extension) := ν
  have : ν₀.IsHaarMeasure := inferInstanceAs ν.IsHaarMeasure
  let μ₀ : Measure Fˣ := (A).μZ
  have : μ₀.IsHaarMeasure := inferInstanceAs (A).μZ.IsHaarMeasure
  obtain ⟨a,b,ha,hb,h⟩ := C.exists_kpTrace_selected_factors v m p μ₀ ν₀ d.D rfl
  refine ⟨a,b,ha,hb,?_⟩
  intro χ Ω hχ ω ξ η hω hξ hη P x hs hm
  have hcη := C.continuous_restrictedCentre v Ω η hη hχ.2.1
  exact C.selectedAt_of_match d m p ξ η a b P x hs
    (h χ Ω hχ ω ξ η hω hξ hcη hη x.1 x.2 hm).2.2

/-- The uncut auxiliary factor is supercuspidal. Every removal retains
matching for the same central measures and preserves all comparison weights. -/
def SelectedRemovalStatement : Prop :=
  ∀ [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    [MeasurableSpace (Subgroup.center B)] (m : Measure (Subgroup.center G))
    (p : Measure (Subgroup.center B)) [m.IsHaarMeasure],
    letI := C.topology
    letI := C.group
    ∀ [BorelSpace (Subgroup.center B)] [p.IsHaarMeasure] (x : (A).Test), (A).IntegralPair x →
    ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧
    ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ), Compat χ Ω →
      ∀ (ω : Fˣ →* ℂˣ) (ξ : Subgroup.center G →* ℂˣ) (η : Subgroup.center B →* ℂˣ),
      (∀ z, ω z = centralIdeleCharacter K χ (kpPlaceIdeleInclusion (.inl v) z)) →
      IsOpen (ω.ker : Set Fˣ) →
      (∀ z, ξ (scalarCenterContinuousEquiv (Nat.succ_pos r) z) = ω z) →
      η.comp (Subgroup.centerCongr (j).symm).toMonoidHom = Ωᵥ Ω →
      C.SelectedAt d m p ξ η a b True x ∧
      ∀ U : Set (A).Lin, ∀ h : (A).Removal U,
        C.SelectedAt d m p ξ η a b False (h.cut x) ∧
        (∀ s : (A).TwistedModel, (A).twistedLinear s (h.cut x) = (A).twistedLinear s x) ∧
        ∀ e : (A).Term, (A).cover e (h.cut x) = (A).cover e x

theorem selectedRemoval : C.SelectedRemovalStatement d := by
  let := C.topology
  let := C.group
  intro _ _ _ m p _ _ _ x hx
  obtain ⟨ν,hν,hmatch⟩ := hx.2.2.2.2.2.1 (A).μZ
  obtain ⟨a,b,ha,hb,h⟩ := C.exists_factorScales d m p ν
  refine ⟨a,b,ha,hb,?_⟩
  intro χ Ω hχ ω ξ η hω ho hξ hη
  have hf := h χ Ω hχ ω ξ η hω hξ hη
  have hm := hmatch ω ho
  refine ⟨hf True x (fun _ => ⟨hx.1,hx.2.1⟩) hm,?_⟩
  intro U hU
  exact ⟨hf False (hU.cut x) False.elim (hU.matching x _ _ ω hm), hU.weights hx⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
