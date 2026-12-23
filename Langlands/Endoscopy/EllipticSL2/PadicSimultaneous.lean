import Langlands.Endoscopy.EllipticSL2.EllipticStability

/-! # Prescribing p-adic elliptic transfers with fixed stable elliptic integrals -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

local instance (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
local instance (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
local instance (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
local instance (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField
attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup
open StableOrbit
open scoped Langlands.Endoscopy.EllipticSL2.Geometric

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]

/-- Equality on the regular elliptic stable orbital integrals for every quadratic
field and every compatible family of quotient measures. -/
def SameEllipticIntegrals (f f₀ : SchwartzBruhat (SL(2, F.Carrier))) : Prop :=
  ∀ (K : Type) [Field K] [Algebra F.Carrier K] [IsGalois F.Carrier K] [IsAlgClosed K]
    (e : F.Carrier) [Fact (¬ IsSquare e)] [MeasurableSpace (Torus e)]
    (z : Torus e) (hz : z.val.val.im ≠ 0) (u : F.Carrierˣ) (hu : u ∉ normSubgroup e)
    (de : Measure (Torus e)) (ν : OrbitMeasures z u), CompatibleOrbits μ de ν →
    let hl := (localStatement.1 F.Carrier e).1
    letI := Finite.of_equiv Bool (Geometric.twoClasses K hl hz hu)
    stableOrbitalIntegral _ _ (Geometric.family K hl hz hu ν) (Geometric.test K f) =
      stableOrbitalIntegral _ _ (Geometric.family K hl hz hu ν) (Geometric.test K f₀)

theorem sameEllipticIntegrals_of_sub_mem {f f₀ : SchwartzBruhat (SL(2, F.Carrier))}
    (hf : f - f₀ ∈ differences dilateTest) : SameEllipticIntegrals μ f f₀ := by
  intro K _ _ _ _ e _ _ z hz u hu de ν h
  let : ProperSpace F.Carrier :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
  exact Geometric.stable_eq_of_sub_mem μ K (localStatement.1 F.Carrier e).1 hz hu h hf

variable {ι : Type*} (d : ι → F.Carrier) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] (dt : ∀ i, Measure (Torus (d i)))
  (ψ : ι → NontrivialAdditiveCharacter F) (t : ι → F.Carrierˣ)
  [Finite ι] [∀ i, (dt i).IsHaarMeasure]
  (hd : Pairwise fun i j => ¬ IsSquare (d i * d j))
  (f₀ : SchwartzBruhat (SL(2, F.Carrier))) (g : ∀ i, SchwartzBruhat (Torus (d i)))

include hd in
theorem padicTransfer_prescribe (hg : ∀ i z, g i z⁻¹ = g i z) :
    ∃ f, f - f₀ ∈ differences dilateTest ∧ SameEllipticIntegrals μ f f₀ ∧
      ∀ i, g i = padicTransfer (d i) (ψ i) μ (dt i) (t i) f := by
  obtain ⟨f,he,hf⟩ := simultaneousTransfer_prescribe d μ dt
    (fun i => padicLambda (d i) (ψ i)) t hd (fun i => padicLambda_ne_zero (d i) (ψ i)) f₀ g hg
  exact ⟨f,hf,sameEllipticIntegrals_of_sub_mem μ hf,fun i => (congrFun he i).symm⟩

include hd in
theorem exists_simultaneous_padicTransfers_iff (u : ι → F.Carrierˣ)
    (hu : ∀ i, u i ∉ normSubgroup (d i)) (m : ∀ i, RegularMeasures (d i) (u i))
    (hm : ∀ i z hz, CompatibleOrbits μ (dt i) (m i z hz)) :
    (∃ f : SchwartzBruhat (SL(2, F.Carrier)), SameEllipticIntegrals μ f f₀ ∧ ∀ i,
      Transfers f (residueNormalizedAbsoluteValue F.Carrier) (padicLambda (d i) (ψ i))
        (t i) (m i) (g i) ∧
      TransfersRoot f (residueNormalizedAbsoluteValue F.Carrier) (padicLambda (d i) (ψ i))
        (t i) (m i) (genuineEquiv (localStatement.1 F.Carrier (d i)).1 (g i))) ↔
    ∀ i z, g i z⁻¹ = g i z := by
  constructor
  · rintro ⟨f,_,hf⟩ i z
    rw [(transfers_iff_eq_padicTransfer (ψ i) μ (dt i) (t i) (hu i) (hm i) f (g i)).mp (hf i).1]
    exact padicTransfer_inv _ _ _ _ _ _
  · intro hg
    obtain ⟨f,_,hs,he⟩ := padicTransfer_prescribe μ d dt ψ t hd f₀ g hg
    exact ⟨f,hs,fun i =>
      ⟨(transfers_iff_eq_padicTransfer (ψ i) μ (dt i) (t i) (hu i) (hm i) f (g i)).mpr (he i),
        (transfersRoot_iff_eq_padicTransfer (ψ i) μ (dt i) (t i) (hu i) (hm i) f (g i)).mpr (he i)⟩⟩

end Langlands.Endoscopy.EllipticSL2
