import Langlands.Endoscopy.EllipticSL2.PadicComparison

/-! # Simultaneous transfer for all continuous auxiliary twists -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

section Family

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup
attribute [local instance high] torusTopology

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
  [TotallyDisconnectedSpace F] {d : F} [Fact (¬ IsSquare d)] (hl : LocalClasses d)

/-- All auxiliary twists of one genuine test, indexed by the continuous characters. -/
def auxiliaryFamily : genuineTests d →ₗ[ℂ]
    (∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, auxiliaryTests ρ.toMonoidHom) :=
  LinearMap.pi fun ρ => (testComparison
    (auxiliaryCharacter_isLocallyConstant (ρ := ρ.toMonoidHom) ρ.continuous) hl).toLinearMap

theorem auxiliaryFamily_apply (G : genuineTests d) (ρ : (Extension d)ˣ →ₜ* ℂˣ)
    (x : auxiliaryPullback d) :
    (auxiliaryFamily hl G ρ).val.val x.val.1 = G.val.val x.val.2 *
      (auxiliaryMu ρ.toMonoidHom hl x : ℂ) :=
  testComparison_apply hl (auxiliaryCharacter_isLocallyConstant
    (ρ := ρ.toMonoidHom) ρ.continuous) G x

theorem eq_auxiliaryFamily_iff (G : genuineTests d)
    (A : ∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, auxiliaryTests ρ.toMonoidHom) :
    A = auxiliaryFamily hl G ↔ ∀ ρ (x : auxiliaryPullback d),
      (A ρ).val.val x.val.1 = G.val.val x.val.2 * (auxiliaryMu ρ.toMonoidHom hl x : ℂ) := by
  constructor
  · rintro rfl
    exact auxiliaryFamily_apply hl G
  · intro h
    funext ρ
    apply Subtype.ext
    apply Subtype.ext
    funext y
    exact (h ρ (auxiliarySection d y)).trans (auxiliaryFamily_apply hl G ρ
      (auxiliarySection d y)).symm

omit [TotallyDisconnectedSpace F] in
theorem genuineTestsEquiv_symm_even_iff (G : genuineTests d) :
    (genuineTestsEquiv hl).symm G ∈ evenTests d ↔ ∀ q, G.val.val q⁻¹ = G.val.val q := by
  have h := genuineTestsEquiv_even_iff hl ((genuineTestsEquiv hl).symm G)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

end Family

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField torus_isTopologicalGroup
attribute [local instance high] torusTopology

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  LocalFieldTopology.totallyDisconnectedSpace

private local instance (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]

set_option maxHeartbeats 1600000

section Single

variable {d : F.Carrier} [Fact (¬ IsSquare d)] [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]
  (dt : Measure (Torus d)) [dt.IsHaarMeasure] (ψ : NontrivialAdditiveCharacter F)
  (t : F.Carrierˣ) (f : SchwartzBruhat (SL(2, F.Carrier)))
  (G : genuineTests d) (A : ∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, auxiliaryTests ρ.toMonoidHom)

theorem padicGenuineTransfer_eq_iff :
    padicGenuineTransfer μ dt ψ t f = G ↔
      AllPadicTransfers μ dt ψ t f ((genuineTestsEquiv (localStatement.1 F.Carrier d).1).symm G) := by
  rw [allPadicTransfers_iff]
  exact eq_comm.trans (genuineTestsEquiv (localStatement.1 F.Carrier d).1).symm_apply_eq.symm

theorem padicComparison_eq_iff :
    (padicGenuineTransfer μ dt ψ t f = G ∧
      ∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, padicAuxiliaryTransfer μ dt ψ t
        (ρ := ρ.toMonoidHom) ρ.continuous f = A ρ) ↔
    AllPadicTransfers μ dt ψ t f ((genuineTestsEquiv (localStatement.1 F.Carrier d).1).symm G) ∧
      A = auxiliaryFamily (localStatement.1 F.Carrier d).1 G := by
  rw [← padicGenuineTransfer_eq_iff]
  refine and_congr_right (fun he => ?_)
  rw [← he]
  constructor
  · intro h
    funext ρ
    exact (h ρ).symm.trans (padicTransfer_comparison μ dt ψ t
      (ρ := ρ.toMonoidHom) ρ.continuous f).symm
  · rintro rfl ρ
    exact (padicTransfer_comparison μ dt ψ t (ρ := ρ.toMonoidHom) ρ.continuous f).symm

end Single

variable {ι : Type*} (d : ι → F.Carrier) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) (ψ : ι → NontrivialAdditiveCharacter F)
  (t : ι → F.Carrierˣ) [Finite ι] [∀ i, (dt i).IsHaarMeasure]
  (hd : Pairwise fun i j => ¬ IsSquare (d i * d j))
  (f₀ : SchwartzBruhat (SL(2, F.Carrier))) (G : ∀ i, genuineTests (d i))
  (A : ∀ i (ρ : (Extension (d i))ˣ →ₜ* ℂˣ), auxiliaryTests ρ.toMonoidHom)

include hd in
/-- The finite set of tori may carry all continuous twists at once. -/
theorem exists_padicComparison_fixed_regular_iff :
    (∃ f, SameRegularStableIntegrals μ f f₀ ∧ ∀ i,
      padicGenuineTransfer μ (dt i) (ψ i) (t i) f = G i ∧
      ∀ ρ : (Extension (d i))ˣ →ₜ* ℂˣ, padicAuxiliaryTransfer μ (dt i) (ψ i) (t i)
        (ρ := ρ.toMonoidHom) ρ.continuous f = A i ρ) ↔
    ∀ i, (∀ q, (G i).val.val q⁻¹ = (G i).val.val q) ∧
      A i = auxiliaryFamily (localStatement.1 F.Carrier (d i)).1 (G i) := by
  let g := fun i => (genuineTestsEquiv (localStatement.1 F.Carrier (d i)).1).symm (G i)
  have ho := exists_padicTransfers_fixed_regular_iff μ d dt ψ t hd f₀ g
  have he (i : ι) : (∀ z, g i z⁻¹ = g i z) ↔ ∀ q, (G i).val.val q⁻¹ = (G i).val.val q :=
    genuineTestsEquiv_symm_even_iff (localStatement.1 F.Carrier (d i)).1 (G i)
  constructor
  · rintro ⟨f,hf,h⟩
    have ha (i : ι) := (padicComparison_eq_iff μ (dt i) (ψ i) (t i) f (G i) (A i)).mp (h i)
    have H := ho.mp ⟨f,hf,fun i => (ha i).1⟩
    exact fun i => ⟨(he i).mp (H i), (ha i).2⟩
  · intro h
    obtain ⟨f,hf,H⟩ := ho.mpr (fun i => (he i).mpr (h i).1)
    exact ⟨f,hf,fun i => (padicComparison_eq_iff μ (dt i) (ψ i) (t i) f (G i) (A i)).mpr
      ⟨H i, (h i).2⟩⟩

end Langlands.Endoscopy.EllipticSL2
