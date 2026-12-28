import Langlands.Endoscopy.Weighted.PointedCharacter
import Langlands.Endoscopy.Weighted.InvariantLeviDirectionsProof
import Langlands.Endoscopy.Weighted.StandardChange
import Langlands.Endoscopy.Nonstandard.FullLeviTransferProof

/-! # Local Lie families for the two groups of a pointed datum -/

noncomputable section
namespace Langlands.Ngo.PointedDatum

open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.Nonstandard

universe u i x y
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {ρG : Γ →* basedAutomorphisms D.datum D.base} (d : PointedDatum D ρG)

/-- The Weyl group of the centralizer embeds into the ambient Weyl group. -/
theorem endoscopic_weyl_dvd : Nat.card d.H.datum.weylGroup ∣ Nat.card D.datum.weylGroup :=
  Subgroup.card_dvd_of_injective (weylInclusion (kappaRootSubdatum D d.κ))
    (weylInclusion_injective (kappaRootSubdatum D d.κ))

variable [Finite Γ] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (π : UnramifiedQuotient F Γ)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (e : V ≃ₗ[ℝ] RealCocharacters D) (es : Unit → V ≃ₗ[ℝ] RealCocharacters d.H)

omit [TopologicalSpace Γ] in
/-- A full Levi needs only an invariant regular direction, supplied by the base. -/
theorem full_directions (ρ : Γ →* basedAutomorphisms D.datum D.base) :
    LeviDirections (ambientAction ρ) Set.univ := by
  have hb (g : Γ) : (ambientAction ρ g).indexEquiv '' D.simple = D.simple := by
    ext i
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ((ρ g).property j).mp hj
    · intro hi
      obtain ⟨j, rfl⟩ := (ambientAction ρ g).indexEquiv.surjective i
      exact ⟨j, ((ρ g).property j).mpr hi, rfl⟩
  obtain ⟨y, hy, hy'⟩ := (invariantLeviDirections _ Set.univ hb).1
  exact ⟨⟨0, by simp, by simp⟩, y, hy, fun i _ => hy' i⟩

omit [TopologicalSpace Γ] in
private theorem prescribed_family {σ : Γ →* D.datum.Aut}
    (C : LocalLevi π σ Set.univ) (hM : IsQuasiSplit C.M) (hi : C.Integral) :
    ∃ U : LocalLieFamily C e, U.ComparisonData := by
  obtain ⟨U, hu, hs⟩ := (localLieFamily C e).unit C e
    (rationalPinned π σ Set.univ C.M C.P C.L)
    (leviHeightStatement π σ Set.univ C.M C.P C.L e) hi
  exact ⟨U, hu, hs, hM, GeometricLie.weylUnitCentralizer _ C.P.toSplitPinning⟩

/-- On prescribed integral full Levi models the two families and their
ordinary comparison data can be chosen in any characteristic. -/
theorem exists_prescribed_data (C : LocalLevi π (ambientAction ρG) Set.univ)
    (H : LocalLevi π d.endoscopicAction Set.univ)
    (hC : IsQuasiSplit C.M) (hc : C.Integral) (hH : IsQuasiSplit H.M) (hh : H.Integral) :
    ∃ (U : LocalLieFamily C e) (W : LocalLieFamily H (es ())),
      (d.unweightedData (es := es) U W).Good := by
  obtain ⟨U, hu⟩ := prescribed_family π e C hC hc
  obtain ⟨W, hw⟩ := prescribed_family π (es ()) H hH hh
  exact ⟨U, W, d.unweightedData_good (es := es) U W hu hw⟩

/-- Over a local field of positive characteristic prime to the ambient
Weyl order, construct both quasi-split groups with normalized families. -/
theorem exists_good_data (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) :
    ∃ X : (StandardDiagram.unweighted (ambientAction ρG) Set.univ d.restriction).LocalData
        π e es d.unitCharacter, X.Good ∧ IsQuasiSplit X.C.G ∧ IsQuasiSplit (X.Ci ()).G := by
  obtain ⟨_, U, hu⟩ := FullLeviTransferProof.family (π := π) e hw (full_directions ρG)
  have hh : ¬ p ∣ Nat.card d.H.datum.weylGroup := fun h => hw (h.trans d.endoscopic_weyl_dvd)
  obtain ⟨_, W, hv⟩ := FullLeviTransferProof.family (π := π) (es ()) hh (full_directions d.ρH)
  exact ⟨d.unweightedData (es := es) U W,
    d.unweightedData_good (es := es) U W hu.comparisonData hv.comparisonData,
    hu.ambient, hv.ambient⟩

attribute [local instance] LocalField.Laurent.valuativeRel

/-- Specialization to the comparison field of the characteristic change. -/
theorem exists_laurent_data {n : ℕ} (hr : Module.finrank ℤ D.X ≤ n)
    (hg : WaldspurgerGood n (ringChar (LocalField.ResidueField F))) :
    ∃ Y : (StandardDiagram.unweighted (ambientAction ρG) Set.univ d.restriction).LocalData
        (ComparisonFields.laurent π).other e es d.unitCharacter,
      Y.Good ∧ IsQuasiSplit Y.C.G ∧ IsQuasiSplit (Y.Ci ()).G := by
  obtain ⟨hchar, hp⟩ := ComparisonFields.laurent_char (LocalField.ResidueField F)
  let : Fact (ringChar (LocalField.ResidueField F)).Prime := ⟨hp⟩
  let : CharP (LaurentSeries (LocalField.ResidueField F)) (ringChar (LocalField.ResidueField F)) := by
    rw [← hchar]
    infer_instance
  exact d.exists_good_data (ComparisonFields.laurent π).other e es _
    (hg.weyl_order hr (ambientAction ρG))

/-- Fix a single pair of local models for all integral regular parameters. -/
def laurentData {n : ℕ} (hr : Module.finrank ℤ D.X ≤ n)
    (hg : WaldspurgerGood n (ringChar (LocalField.ResidueField F))) :
    (StandardDiagram.unweighted (ambientAction ρG) Set.univ d.restriction).LocalData
      (ComparisonFields.laurent π).other e es d.unitCharacter :=
  (d.exists_laurent_data π e es hr hg).choose

theorem laurentData_spec {n : ℕ} (hr : Module.finrank ℤ D.X ≤ n)
    (hg : WaldspurgerGood n (ringChar (LocalField.ResidueField F))) :
    let Y := d.laurentData π e es hr hg
    Y.Good ∧ IsQuasiSplit Y.C.G ∧ IsQuasiSplit (Y.Ci ()).G :=
  (d.exists_laurent_data π e es hr hg).choose_spec

end Langlands.Ngo.PointedDatum
