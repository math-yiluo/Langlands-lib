import Langlands.Endoscopy.EllipticSL2.RegularOrbits
import Langlands.Endoscopy.EllipticSL2.CharacterMatching
import Langlands.Endoscopy.EllipticSL2.PadicRegular
import Langlands.Endoscopy.EllipticSL2.RealInversion

/-! # Separation of regular orbital integrals by stable integrals and transferred characters -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

open _root_.Langlands.Endoscopy.EllipticSL2.Geometric

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact sl2_secondCountable orbitBorel
attribute [local instance high] torusTopology orbitMeasurable

section General

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F]
  [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))] (μ : Measure (SL(2, F)))

/-- The equivalence relation on tests given by all regular semisimple orbital integrals. -/
def regularOrbitSetoid {T : Type*} (read : T → SL(2, F) → ℂ) : Setoid T where
  r f g := SameRegularOrbits μ (read f) (read g)
  iseqv := by
    constructor
    · intro f δ _ dc _ _ ν _
      rfl
    · intro f g h δ hδ dc _ _ ν hw
      exact (h δ hδ dc ν hw).symm
    · intro f g k h h' δ hδ dc _ _ ν hw
      exact (h δ hδ dc ν hw).trans (h' δ hδ dc ν hw)

variable [CharZero F] {μ} {f g : SL(2, F) → ℂ} {d : F} [Fact (¬ IsSquare d)]
  [MeasurableSpace (Torus d)] {dt : Measure (Torus d)} {u : Fˣ}
  (hl : LocalClasses d)

omit [ProperSpace F] in
theorem SameRegularOrbits.stable (h : SameRegularOrbits μ f g)
    (K : Type) [Field K] [Algebra F K] [IsGalois F K] [IsAlgClosed K]
    {z : Torus d} (hz : z.val.val.im ≠ 0) (hu : u ∉ normSubgroup d)
    {ν : OrbitMeasures z u} (hν : CompatibleOrbits μ dt ν) :
    stableIntegral K ν f hl hz hu = stableIntegral K ν g hl hz hu := by
  rw [stableIntegral_eq, stableIntegral_eq, h.orbitValue hz hν, h.orbitValue hz hν]

variable {m : RegularMeasures d u} (hu : u ∉ normSubgroup d)
  (hm : ∀ z hz, CompatibleOrbits μ dt (m z hz))
  {v : AbsoluteValue F ℝ} {L : ℂ} {t : Fˣ} {a b : Torus d → ℂ}
  (ha : Continuous a) (hb : Continuous b)
  (hta : Transfers f v L t m a) (htb : Transfers g v L t m b)

omit [ProperSpace F] in
include hl hu hm ha hb hta htb in
theorem SameRegularOrbits.coefficients (h : SameRegularOrbits μ f g) :
    characterIntegral dt a = characterIntegral dt b := by
  suffices a = b by rw [this]
  apply eq_of_eqOn_regular ha hb
  intro z hz
  rw [(transfers_iff_difference _ _ _ _ hl m hu _).mp hta z hz,
    (transfers_iff_difference _ _ _ _ hl m hu _).mp htb z hz,
    orbitalDifference, orbitalDifference, h.orbitValue hz (hm z hz), h.orbitValue hz (hm z hz)]

include hu hm ha hb hta htb in
theorem groupOrbit_eq_of_coefficients [BorelSpace (Torus d)] [dt.IsHaarMeasure]
    (hs : CharactersSeparate (Torus d)) (hL : L ≠ 0) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hc : characterIntegral dt a = characterIntegral dt b)
    {z : Torus d} (hz : z.val.val.im ≠ 0)
    (hstable : stableIntegral (AlgebraicClosure F) (m z hz) f hl hz hu =
      stableIntegral (AlgebraicClosure F) (m z hz) g hl hz hu) (j : Bool) :
    groupOrbit μ f (orbitRep z u j) = groupOrbit μ g (orbitRep z u j) := by
  have he := eq_of_characterIntegral_eq dt hs ha hb hc
  rw [(hm z hz).groupOrbit_eq hz hf hfc, (hm z hz).groupOrbit_eq hz hg hgc,
    (transfers_iff_orbitFromTransfer (AlgebraicClosure F) hl hu f v L t m a hL).mp hta z hz j,
    (transfers_iff_orbitFromTransfer (AlgebraicClosure F) hl hu g v L t m b hL).mp htb z hz j,
    hstable, he]

end General

section Real

open RealSheets

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → ℝ) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure] (a t : ι → ℝˣ)

omit [μ.IsHaarMeasure] in
theorem SameRealRegularIntegrals.trans_symm {f g f₀ : groupTests}
    (hf : SameRealRegularIntegrals μ f f₀) (hg : SameRealRegularIntegrals μ g f₀) :
    SameRealRegularIntegrals μ f g := by
  constructor
  · intro K _ _ _ _ e _ _ z hz v hv de ν hm
    exact (hf.1 K e z hz v hv de ν hm).trans (hg.1 K e z hz v hv de ν hm).symm
  · intro δ r hr hs dc _ _ ν hw
    exact (hf.2 δ r hr hs dc ν hw).trans (hg.2 δ r hr hs dc ν hw).symm

theorem sameRegularOrbits_iff_real (hd : ∀ e : ℝ, ¬ IsSquare e → ∃ i, IsSquare (e * d i))
    (f g : groupTests) :
    SameRegularOrbits μ f.val g.val ↔ SameRealRegularIntegrals μ f g ∧ ∀ i,
      characterIntegral (dt i) (realTransfer (a i) μ (dt i) (t i) f).val =
      characterIntegral (dt i) (realTransfer (a i) μ (dt i) (t i) g).val := by
  have he (i : ι) := exists_realTransfer (a i) μ (dt i) (t i)
  have ht (i : ι) (f : groupTests) := test_continuous (coords_continuous (d i))
    (realTransfer (a i) μ (dt i) (t i) f)
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro K _ _ _ _ e _ _ z hz u hu de ν hm
      exact h.stable (localStatement.2.1 e).1 K hz hu hm
    · intro δ r hr hs
      exact h δ (splitTrace_regular hr hs)
    · intro i
      obtain ⟨m,hm,heq⟩ := he i
      exact h.coefficients (localStatement.2.1 (d i)).1 (neg_one_not_norm (d i)) hm
        (ht i f) (ht i g) ((heq f _).mpr rfl) ((heq g _).mpr rfl)
  · rintro ⟨hs,hc⟩
    apply sameRegularOrbits_of_split_of_elliptic (test_continuous matrixCoords_proper.continuous f)
      f.property.1 (test_continuous matrixCoords_proper.continuous g) g.property.1 d
      (fun i => (localStatement.2.1 (d i)).1) hd hs.2
    intro i z hz
    obtain ⟨m,hm,heq⟩ := he i
    have hu := neg_one_not_norm (d i)
    have hL : realLambda (a i) ≠ 0 := by
      intro h
      simpa [h] using realLambda_sq (a i)
    exact ⟨-1,hu,groupOrbit_eq_of_coefficients (localStatement.2.1 (d i)).1 hu hm
      (ht i f) (ht i g) ((heq f _).mpr rfl) ((heq g _).mpr rfl) (charactersSeparate_realTorus (d i))
      hL (test_continuous matrixCoords_proper.continuous f) f.property.1
      (test_continuous matrixCoords_proper.continuous g) g.property.1 (hc i) hz
      (hs.1 (AlgebraicClosure ℝ) (d i) z hz (-1) hu (dt i) (m z hz) (hm z hz))⟩

end Real

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance orbitSeparationTopology (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance orbitSeparationValuation (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance orbitSeparationLocalField (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance orbitSeparationCharZero (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier
attribute [local instance] LocalGalois.localNormedField LocalFieldTopology.totallyDisconnectedSpace

private local instance orbitSeparationProper (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

set_option maxHeartbeats 1600000

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → F.Carrier) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure]
  (ψ : ι → NontrivialAdditiveCharacter F) (t : ι → F.Carrierˣ)

omit [μ.IsHaarMeasure] in
theorem SameRegularStableIntegrals.trans_symm {f g f₀ : SchwartzBruhat (SL(2, F.Carrier))}
    (hf : SameRegularStableIntegrals μ f f₀) (hg : SameRegularStableIntegrals μ g f₀) :
    SameRegularStableIntegrals μ f g := by
  constructor
  · intro K _ _ _ _ e _ _ z hz v hv de ν hm
    exact (hf.1 K e z hz v hv de ν hm).trans (hg.1 K e z hz v hv de ν hm).symm
  · intro δ r hr hs dc _ _ ν hw
    exact (hf.2 δ r hr hs dc ν hw).trans (hg.2 δ r hr hs dc ν hw).symm

theorem sameRegularOrbits_iff_padic
    (hd : ∀ e : F.Carrier, ¬ IsSquare e → ∃ i, IsSquare (e * d i))
    (f g : SchwartzBruhat (SL(2, F.Carrier))) :
    SameRegularOrbits μ f g ↔ SameRegularStableIntegrals μ f g ∧ ∀ i,
      characterIntegral (dt i) (padicTransfer (d i) (ψ i) μ (dt i) (t i) f) =
      characterIntegral (dt i) (padicTransfer (d i) (ψ i) μ (dt i) (t i) g) := by
  have he (i : ι) := exists_padicTransfer (ψ i) μ (dt i) (t i)
  have ht (i : ι) (f : SchwartzBruhat (SL(2, F.Carrier))) :=
    (padicTransfer (d i) (ψ i) μ (dt i) (t i) f).continuous
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro K _ _ _ _ e _ _ z hz u hu de ν hm
      exact h.stable (localStatement.1 F.Carrier e).1 K hz hu hm
    · intro δ r hr hs
      exact h δ (splitTrace_regular hr hs)
    · intro i
      obtain ⟨u,hu,m,hm,heq⟩ := he i
      exact h.coefficients (localStatement.1 F.Carrier (d i)).1 hu hm
        (ht i f) (ht i g) ((heq f _).mpr rfl) ((heq g _).mpr rfl)
  · rintro ⟨hs,hc⟩
    apply sameRegularOrbits_of_split_of_elliptic f.continuous f.hasCompactSupport g.continuous
      g.hasCompactSupport d (fun i => (localStatement.1 F.Carrier (d i)).1) hd hs.2
    intro i z hz
    obtain ⟨u,hu,m,hm,heq⟩ := he i
    exact ⟨u,hu,groupOrbit_eq_of_coefficients (localStatement.1 F.Carrier (d i)).1 hu hm
      (ht i f) (ht i g) ((heq f _).mpr rfl) ((heq g _).mpr rfl)
      (charactersSeparate_nonarchimedeanTorus (d i)) (padicLambda_ne_zero (d i) (ψ i))
      f.continuous f.hasCompactSupport g.continuous g.hasCompactSupport (hc i) hz
      (hs.1 (AlgebraicClosure F.Carrier) (d i) z hz u hu (dt i) (m z hz) (hm z hz))⟩

end Padic

end Langlands.Endoscopy.EllipticSL2
