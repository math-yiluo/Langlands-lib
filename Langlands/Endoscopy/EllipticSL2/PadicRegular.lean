import Langlands.Endoscopy.EllipticSL2.SplitStability
import Langlands.Endoscopy.EllipticSL2.PadicSimultaneous

/-! # Simultaneous elliptic transfer at fixed regular stable orbital integrals -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence
  Langlands.QuotientIntegration Langlands.TraceFormula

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

attribute [local instance] LocalGalois.localNormedField torus_isTopologicalGroup orbitBorel
attribute [local instance high] torusTopology orbitMeasurable

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]

/-- Equality of stable integrals on the quadratic elliptic models and ordinary
integrals at every regular split representative. -/
def SameRegularStableIntegrals (f f₀ : SchwartzBruhat (SL(2, F.Carrier))) : Prop :=
  SameEllipticIntegrals μ f f₀ ∧
    ∀ (δ : SL(2, F.Carrier)) (r : F.Carrierˣ), (r : F.Carrier) ≠ ↑r⁻¹ →
      δ.val.trace = (r : F.Carrier) + ↑r⁻¹ →
      ∀ (dc : Measure (orbitCentralizer δ)) [dc.IsHaarMeasure] [dc.IsMulRightInvariant]
        (ν : Measure (orbitQuotient δ)), IsCompatible (orbitCentralizer δ) μ dc ν →
        orbitalIntegral δ ν f = orbitalIntegral δ ν f₀

theorem sameRegularStableIntegrals_of_sub_mem {f f₀ : SchwartzBruhat (SL(2, F.Carrier))}
    (hf : f - f₀ ∈ differences dilateTest) : SameRegularStableIntegrals μ f f₀ := by
  let : ProperSpace F.Carrier :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
  refine ⟨sameEllipticIntegrals_of_sub_mem μ hf, ?_⟩
  intro δ r hr h dc _ _ ν hν
  exact orbitalIntegral_split_eq_of_sub_mem hr h hν hf

section OneTorus

variable {e : F.Carrier} [Fact (¬ IsSquare e)] [MeasurableSpace (Torus e)]
  (de : Measure (Torus e)) (ψ : NontrivialAdditiveCharacter F) (t : F.Carrierˣ)
  (f : SchwartzBruhat (SL(2, F.Carrier))) (g : SchwartzBruhat (Torus e))

/-- The three transfer identities for all compatible regular measures, non-norm
representatives and auxiliary data satisfying the parameter identity. -/
def AllPadicTransfers : Prop :=
  ∀ (u : F.Carrierˣ), u ∉ normSubgroup e → ∀ (m : RegularMeasures e u),
    (∀ z hz, CompatibleOrbits μ de (m z hz)) →
    let hl := (localStatement.1 F.Carrier e).1
    let v := residueNormalizedAbsoluteValue F.Carrier
    let L := padicLambda e ψ
    Transfers f v L t m g ∧ TransfersRoot f v L t m (genuineEquiv hl g) ∧
      ∀ (ρ χ : (Extension e)ˣ →* ℂˣ) (θ : Torus e →* ℂˣ) (s : F.Carrierˣ),
        IsChi e χ → (∀ x, rootParameter χ x * θ (hilbertMap e x) = 1) →
        TransfersAuxiliary f v L t ρ χ θ s m (auxiliaryComparison ρ hl (genuineEquiv hl g))

theorem allPadicTransfers_iff [BorelSpace (Torus e)] [de.IsHaarMeasure] :
    AllPadicTransfers μ de ψ t f g ↔ g = padicTransfer e ψ μ de t f := by
  constructor
  · intro h
    obtain ⟨u,hu,m,hm,he⟩ := exists_padicTransfer ψ μ de t
    exact (he f g).mp (h u hu m hm).1
  · intro h u hu m hm
    exact ⟨(transfers_iff_eq_padicTransfer ψ μ de t hu hm f g).mpr h,
      (transfersRoot_iff_eq_padicTransfer ψ μ de t hu hm f g).mpr h, fun ρ χ θ s hχ hθ =>
      (transfersAuxiliary_iff_eq_padicTransfer ψ μ de t hu hm f g ρ χ θ s hχ hθ).mpr h⟩

end OneTorus

variable {ι : Type*} (d : ι → F.Carrier) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) (ψ : ι → NontrivialAdditiveCharacter F)
  (t : ι → F.Carrierˣ) [Finite ι] [∀ i, (dt i).IsHaarMeasure]
  (hd : Pairwise fun i j => ¬ IsSquare (d i * d j))
  (f₀ : SchwartzBruhat (SL(2, F.Carrier))) (g : ∀ i, SchwartzBruhat (Torus (d i)))

include hd in
theorem exists_padicTransfers_fixed_regular_iff :
    (∃ f, SameRegularStableIntegrals μ f f₀ ∧
      ∀ i, AllPadicTransfers μ (dt i) (ψ i) (t i) f (g i)) ↔
    ∀ i z, g i z⁻¹ = g i z := by
  constructor
  · rintro ⟨f,_,hf⟩ i z
    rw [(allPadicTransfers_iff μ (dt i) (ψ i) (t i) f (g i)).mp (hf i)]
    exact padicTransfer_inv _ _ _ _ _ _
  · intro hg
    obtain ⟨f,hf,_,he⟩ := padicTransfer_prescribe μ d dt ψ t hd f₀ g hg
    exact ⟨f,sameRegularStableIntegrals_of_sub_mem μ hf,fun i =>
      (allPadicTransfers_iff μ (dt i) (ψ i) (t i) f (g i)).mpr (he i)⟩

end Langlands.Endoscopy.EllipticSL2
