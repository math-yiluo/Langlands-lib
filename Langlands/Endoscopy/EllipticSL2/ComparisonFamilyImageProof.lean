import Langlands.Endoscopy.EllipticSL2.ComparisonFamilyImage

/-! # Joint image of elliptic SL₂ transfers for independent comparison functions -/

noncomputable section

open MeasureTheory Langlands.LocalField

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact sl2_secondCountable
attribute [local instance high] torusTopology

universe u

/-- The genuine integrals alone determine the common coefficients. -/
theorem HasCharacterIntegrals.unique {F : Type} [NontriviallyNormedField F] [ProperSpace F]
    [CharZero F] {d : F} [Fact (¬ IsSquare d)] {hl : LocalClasses d}
    [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] {dt : Measure (Torus d)}
    {φ : genuineSpace d} {A : ∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, auxiliarySpace ρ.toMonoidHom}
    {c c' : (Torus d →ₜ* ℂˣ) → ℂ} (h : HasCharacterIntegrals hl dt φ A c)
    (h' : HasCharacterIntegrals hl dt φ A c') : c = c' := by
  let : MeasurableSpace (rootCover d) := borel _
  let : BorelSpace (rootCover d) := ⟨rfl⟩
  exact funext fun θ => (h θ).1.symm.trans (h' θ).1

open RealSheets in
theorem realComparisonFamilyImage : RealComparisonFamilyImage.{u} := by
  intro _ _ μ _ ι d _ _ _ dt _ a t f₀ φ A hφ hA
  constructor
  · rintro ⟨f, hs, hf⟩
    let c := fun i => characterIntegral (dt i) (realTransfer (a i) μ (dt i) (t i) f).val
    have hc (i : ι) : HasCharacterIntegrals (localStatement.2.1 (d i)).1 (dt i)
        (φ i) (A i) (c i) := by
      obtain ⟨m, hm, _⟩ := exists_realTransfer (a i) μ (dt i) (t i)
      have hv := neg_one_not_norm (d i)
      exact (realTransfersComparisonFamily_iff (a i) μ (dt i) (t i) hv hm f (hφ i) (hA i)).mp
        (hf i (-1) hv m hm)
    exact ⟨c, ⟨(exists_realTransfers_coefficients_iff μ d dt a t f₀ c).mp
      ⟨f, hs, fun _ => rfl⟩, hc⟩, fun _ h => funext fun i => (h.2 i).unique (hc i)⟩
  · rintro ⟨c, ⟨hc, h⟩, _⟩
    obtain ⟨f, hs, hf⟩ := (exists_realTransfers_coefficients_iff μ d dt a t f₀ c).mpr hc
    refine ⟨f, hs, ?_⟩
    intro i v hv m hm
    apply (realTransfersComparisonFamily_iff (a i) μ (dt i) (t i) hv hm f (hφ i) (hA i)).mpr
    rw [hf i]
    exact h i

attribute [local instance] LocalGalois.localNormedField LocalFieldTopology.totallyDisconnectedSpace

set_option maxHeartbeats 1600000 in
theorem padicComparisonFamilyImage : PadicComparisonFamilyImage.{u} := by
  intro p _ F _ _ μ _ ι d _ _ _ dt _ ψ t f₀ φ A hφ hA
  let := F.canonicalTopologicalData.topology
  let := F.canonicalTopologicalData.valuativeRel
  let := F.canonicalTopologicalData.localField
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let : ProperSpace F.Carrier :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F.Carrier
  constructor
  · rintro ⟨f, hs, hf⟩
    let c := fun i => characterIntegral (dt i) (padicTransfer (d i) (ψ i) μ (dt i) (t i) f)
    have hc (i : ι) : HasCharacterIntegrals (localStatement.1 F.Carrier (d i)).1 (dt i)
        (φ i) (A i) (c i) := by
      obtain ⟨v, hv, m, hm, _⟩ := exists_padicTransfer (ψ i) μ (dt i) (t i)
      exact (padicTransfersComparisonFamily_iff μ (dt i) (ψ i) (t i) hv hm f (hφ i) (hA i)).mp
        (hf i v hv m hm)
    exact ⟨c, ⟨(exists_padicTransfers_coefficients_iff μ d dt ψ t f₀ c).mp
      ⟨f, hs, fun _ => rfl⟩, hc⟩, fun _ h => funext fun i => (h.2 i).unique (hc i)⟩
  · rintro ⟨c, ⟨hc, h⟩, _⟩
    obtain ⟨f, hs, hf⟩ := (exists_padicTransfers_coefficients_iff μ d dt ψ t f₀ c).mpr hc
    refine ⟨f, hs, ?_⟩
    intro i v hv m hm
    apply (padicTransfersComparisonFamily_iff μ (dt i) (ψ i) (t i) hv hm f (hφ i) (hA i)).mpr
    rw [hf i]
    exact h i

/-- The joint image at fixed regular stable integrals, for any indexing type. -/
theorem comparisonFamilyImage : ComparisonFamilyImageStatement.{u} :=
  ⟨realComparisonFamilyImage, padicComparisonFamilyImage⟩

end Langlands.Endoscopy.EllipticSL2
