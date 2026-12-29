import Langlands.Stabilization.Geometric.RegularHaarTransport

/-! Normalizing measures on centralizers by an invariant neighborhood. -/

noncomputable section
set_option autoImplicit false
open Langlands.TraceFormula Langlands.QuotientIntegration MeasureTheory Topology
open scoped Classical ENNReal NNReal

namespace Langlands.Stabilization.Geometric.OrbitalLift

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] {x : H} {U : Set H} {σ τ : Measure H}

/-- The image of bi-invariant Haar measure giving mass one to the part
of the centralizer in `U`. -/
def UnitMass (U : Set H) (x : H) (σ : Measure H) : Prop := HaarImage x σ ∧ σ U = 1

theorem UnitMass.unique (hs : UnitMass U x σ) (ht : UnitMass U x τ) : σ = τ := by
  obtain ⟨⟨v,hv,_,rfl⟩,hs⟩ := hs
  obtain ⟨⟨w,hw,_,rfl⟩,ht⟩ := ht
  let C := twistedCentralizer (MonoidHom.id _) x
  have : LocallyCompactSpace C := (isClosed_centralizer_id x).locallyCompactSpace
  have : SecondCountableTopology C := IsEmbedding.subtypeVal.secondCountableTopology
  have e := Measure.isMulLeftInvariant_eq_smul v w
  rw [e,Measure.map_smul _ measurable_subtype_coe.aemeasurable,Measure.smul_apply,ht] at hs
  have he : Measure.haarScalarFactor v w = 1 := by simpa using hs
  rw [e,he,one_smul]

omit [SecondCountableTopology H] in
theorem exists_unitMass (hx : IsMulCommutative (twistedCentralizer (MonoidHom.id _) x))
    (hu : MeasurableSet U) (h1 : U ∈ 𝓝 (1 : H))
    (hb : ∃ B : Set H, IsCompact B ∧ ∀ y ∈ twistedCentralizer (MonoidHom.id _) x,
      y ∈ U → y ∈ B) : ∃ σ, UnitMass U x σ := by
  obtain ⟨B,hB,sub⟩ := hb
  obtain ⟨_,v,hv,hr,rfl⟩ := exists_haarImage x hx
  let C := twistedCentralizer (MonoidHom.id _) x
  let S : Set C := Subtype.val ⁻¹' U
  have hpos : v S ≠ 0 := (Measure.measure_pos_of_mem_nhds v
    (show S ∈ 𝓝 (1 : C) from continuous_subtype_val.continuousAt h1)).ne'
  have htop : v S ≠ ∞ := by
    have he : IsClosedEmbedding (Subtype.val : C → H) :=
      (isClosed_centralizer_id x).isClosedEmbedding_subtypeVal
    exact ((measure_mono (show S ⊆ Subtype.val ⁻¹' B from fun a ha => sub _ a.property ha)).trans_lt
      (he.isCompact_preimage hB).measure_lt_top).ne
  let w := (v S)⁻¹ • v
  have hw : w.IsHaarMeasure := Measure.IsHaarMeasure.smul v
    (ENNReal.inv_ne_zero.mpr htop) (ENNReal.inv_ne_top.mpr hpos)
  refine ⟨w.map Subtype.val,⟨w,hw,inferInstance,rfl⟩,?_⟩
  rw [Measure.map_apply measurable_subtype_coe hu]
  exact ENNReal.inv_mul_cancel hpos htop

/-- Choose a unit mass image where one exists. The zero extension lets the
covariance law hold everywhere, including nonregular points. -/
def unitImage (U : Set H) (x : H) : Measure H :=
  if h : ∃ σ, UnitMass U x σ then h.choose else 0

theorem UnitMass.unitImage_eq (hs : UnitMass U x σ) : unitImage U x = σ := by
  have h : ∃ τ, UnitMass U x τ := ⟨σ,hs⟩
  rw [unitImage,dite_eq_left h]
  exact h.choose_spec.unique hs

theorem unitImage_finite (U : Set H) (x : H) : SigmaFinite (unitImage U x) := by
  unfold unitImage
  split
  next h => exact h.choose_spec.1.finite
  next => infer_instance

omit [IsTopologicalGroup H] [BorelSpace H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] in
theorem unitImage_central (U : Set H) (x k : H) (hk : ∀ a, Commute k a) :
    unitImage U (k * x) = unitImage U x := by
  have e : UnitMass U (k * x) = UnitMass U x := by
    funext σ
    unfold UnitMass HaarImage
    rw [centralizer_mul _ k hk]
  unfold unitImage
  simp only [e]

omit [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] in
theorem UnitMass.move (h : UnitMass U x σ) (hu : MeasurableSet U)
    (hi : ∀ g : H, (fun b => g * b * g⁻¹) ⁻¹' U = U) (g : H) :
    UnitMass U (MulAut.conj g x) (σ.map (fun b => g * b * g⁻¹)) := by
  refine ⟨?_,?_⟩
  · simpa only [one_mul] using h.1.move g 1 (fun _ => Commute.one_left _)
  · rw [Measure.map_apply (by fun_prop) hu,hi,h.2]

theorem unitImage_move (hu : MeasurableSet U)
    (hi : ∀ g : H, (fun b => g * b * g⁻¹) ⁻¹' U = U) (x g : H) :
    unitImage U (MulAut.conj g x) = (unitImage U x).map (fun b => g * b * g⁻¹) := by
  by_cases h : ∃ σ, UnitMass U x σ
  · rw [h.choose_spec.unitImage_eq]
    exact (h.choose_spec.move hu hi g).unitImage_eq
  have h' : ¬ ∃ σ, UnitMass U (MulAut.conj g x) σ := by
    rintro ⟨τ,ht⟩
    have hh := ht.move hu hi g⁻¹
    rw [← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one] at hh
    exact h ⟨_,hh⟩
  rw [unitImage,dite_eq_right h',unitImage,dite_eq_right h,Measure.map_zero]

omit [MeasurableSpace H] [BorelSpace H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H]

/-- The conjugacy saturation of the interior of a compact neighborhood. -/
def conjugateInterior (K : Set H) : Set H := {x | ∃ y ∈ interior K, IsConj x y}

theorem conjugateInterior_open (K : Set H) : IsOpen (conjugateInterior K) := by
  have e : conjugateInterior K = ⋃ g : H, (fun b => g * b * g⁻¹) ⁻¹' interior K := by
    ext x
    simp only [conjugateInterior,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_preimage,isConj_iff]
    constructor
    · rintro ⟨y,hy,g,rfl⟩
      exact ⟨g,hy⟩
    · rintro ⟨g,hg⟩
      exact ⟨_,hg,g,rfl⟩
  rw [e]
  exact isOpen_iUnion fun _ => isOpen_interior.preimage (by fun_prop)

theorem conjugateInterior_nhds {K : Set H} (hk : K ∈ 𝓝 (1 : H)) :
    conjugateInterior K ∈ 𝓝 (1 : H) :=
  (conjugateInterior_open K).mem_nhds ⟨1,mem_interior_iff_mem_nhds.mpr hk,IsConj.refl _⟩

omit [IsTopologicalGroup H] in
theorem conjugateInterior_preimage (K : Set H) (g : H) :
    (fun b => g * b * g⁻¹) ⁻¹' conjugateInterior K = conjugateInterior K := by
  ext x
  have h : IsConj x (g * x * g⁻¹) := isConj_iff.mpr ⟨g,rfl⟩
  exact ⟨fun ⟨y,hy,e⟩ => ⟨y,hy,h.trans e⟩,fun ⟨y,hy,e⟩ => ⟨y,hy,h.symm.trans e⟩⟩

end Langlands.Stabilization.Geometric.OrbitalLift
