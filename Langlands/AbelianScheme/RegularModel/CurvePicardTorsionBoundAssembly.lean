import Langlands.AbelianScheme.CurveNormalizationCoherentBranchBound
import Langlands.AbelianScheme.RegularModel.CurveGeometricGenusComparison
import Langlands.AbelianScheme.RegularModel.CurvePicardTorsionFieldReduction

/-! # The normalization calculation for the Picard torsion bound -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

namespace Langlands.AbelianScheme

private theorem reducedCurvePicardTorsion_bound_and_eq {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p] [IsReduced X]
    (hdim : topologicalKrullDim X ≤ 1) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    letI : X.Over (Spec (.of k)) := ⟨p⟩
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    letI : LocallyOfFinitePresentation p :=
      Langlands.AlgebraicGeometry.NoetherianValuativeCriterion.locallyOfFinitePresentation_of_isNoetherianRing p
    let N := smoothLocusNormalization p
    let ν := fromSmoothLocusNormalization p
    letI : N.Over (Spec (.of k)) := ⟨ν ≫ p⟩
    let T := AddSubgroup.torsionBy (Additive X.Pic) (ℓ : ℤ)
    letI : Module (ZMod ℓ) T := AddSubgroup.torsionBy.zmodModule
    let g := Scheme.arithmeticGenus k X + Scheme.arithmeticGenus k N
    Module.Finite (ZMod ℓ) T ∧ Module.finrank (ZMod ℓ) T ≤ g ∧
      (Module.finrank (ZMod ℓ) T = g ↔
        (coherentNormalizationQuotient ν).finrankH k 0 = normalizationBranchSum ν p.smoothLocus) := by
  classical
  letI : X.Over (Spec (.of k)) := ⟨p⟩
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : LocallyOfFinitePresentation p :=
    Langlands.AlgebraicGeometry.NoetherianValuativeCriterion.locallyOfFinitePresentation_of_isNoetherianRing p
  let N := smoothLocusNormalization p
  let ν := fromSmoothLocusNormalization p
  letI : N.Over (Spec (.of k)) := ⟨ν ≫ p⟩
  let T := AddSubgroup.torsionBy (Additive X.Pic) (ℓ : ℤ)
  letI : Module (ZMod ℓ) T := AddSubgroup.torsionBy.zmodModule
  obtain ⟨hfin, hb, ha⟩ := reducedCurvePicardTorsion_normalization_formulas p hdim ℓ hℓ
  obtain ⟨hfinite, hsurj, -, -⟩ := curveSmoothLocusNormalization_properties p hdim
  haveI : IsFinite ν := hfinite
  haveI : Surjective ν := hsurj
  haveI : IsDominant ν := ⟨ν.surjective.denseRange⟩
  haveI : IsSchemeTheoreticallyDominant ν := .of_isDominant ν
  haveI : IsCurve p := { krullDim_le_one := hdim }
  let V := p.smoothLocus
  have hV : Dense (V : Set X) := p.dense_smoothLocus_of_perfectField
  obtain ⟨hf, hcl, -⟩ := IsCurve.dense_open_finite_complement p V hV
  let S := hf.toFinset
  have hS : (S : Set X) = (V : Set X)ᶜ := hf.coe_toFinset
  obtain ⟨U, hU, hmem, hsep⟩ := exists_affine_charts_isolating S
    (fun x hx ↦ hcl x (show x ∈ (V : Set X)ᶜ from hS ▸ hx))
  have hd : normalizationBranchSum ν V ≤ (coherentNormalizationQuotient ν).finrankH k 0 :=
    (coherentNormalization_finrank_ge_branchSum_on_charts p ν V hV
      (fun W hW ↦ isIso_app_fromSmoothLocusNormalization p hW) S hS U hU hmem hsep).1
  simp only [ν, V] at hd
  refine ⟨hfin, ?_, ?_⟩
  · omega
  · omega

/-- The arithmetic and torsion comparisons establish the exact bound once the affine
normalization residue condition is identified with the completed multicross condition. -/
theorem curvePicardTorsionBound_of_affineBranchCriterion
    (hcriterion : ∀ (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}}
      (p : X ⟶ Spec (.of k)) [IsProper p] [IsReduced X] [ConnectedSpace X]
      [LocallyOfFinitePresentation p]
      (hdim : topologicalKrullDim X = 1) (x : X) (hx : x ∉ p.smoothLocus)
      (hclosed : IsClosed ({x} : Set X)) {U : X.Opens} (hU : IsAffineOpen U) (hxU : x ∈ U)
      (hisol : ∀ y ∈ U, y ∉ p.smoothLocus → y = x),
      letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
      let ν := fromSmoothLocusNormalization p
      letI : IsFinite ν := isFinite_fromSmoothLocusNormalization_of_isProper p
      affineBranchDiagonal p ν x hclosed hU hxU ↔ IsMulticrossPoint p x) :
    CurvePicardTorsionBoundStatement.{u} := by
  classical
  intro k hk X p hp ℓ hprime hdim hℓ
  letI : X.Over (Spec (.of k)) := ⟨p⟩
  obtain ⟨hfin, hb⟩ := curvePicardTorsion_bound_of_reduced_algClosed
    (fun K _ _ Y f _ _ hd l _ hl ↦ by
      obtain ⟨hfin, hb, -⟩ := reducedCurvePicardTorsion_bound_and_eq f hd l hl
      exact ⟨hfin, hb⟩) p hdim ℓ hℓ
  refine ⟨hfin, hb, ?_⟩
  intro hk' hXred hXconn hdim'
  letI : IsAlgClosed k := hk'
  letI : IsReduced X := hXred
  letI : ConnectedSpace X := hXconn
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : LocallyOfFinitePresentation p :=
    Langlands.AlgebraicGeometry.NoetherianValuativeCriterion.locallyOfFinitePresentation_of_isNoetherianRing p
  let ν := fromSmoothLocusNormalization p
  obtain ⟨hfinite, hsurj, -, -⟩ := curveSmoothLocusNormalization_properties p hdim
  letI : IsFinite ν := hfinite
  letI : Surjective ν := hsurj
  letI : IsDominant ν := ⟨ν.surjective.denseRange⟩
  letI : IsSchemeTheoreticallyDominant ν := .of_isDominant ν
  letI : IsCurve p := { krullDim_le_one := hdim }
  let V := p.smoothLocus
  have hV : Dense (V : Set X) := p.dense_smoothLocus_of_perfectField
  obtain ⟨hf, hcl, -⟩ := IsCurve.dense_open_finite_complement p V hV
  let S := hf.toFinset
  have hS : (S : Set X) = (V : Set X)ᶜ := hf.coe_toFinset
  obtain ⟨U, hU, hmem, hsep⟩ := exists_affine_charts_isolating S
    (fun x hx ↦ hcl x (show x ∈ (V : Set X)ᶜ from hS ▸ hx))
  have hd := (coherentNormalization_finrank_ge_branchSum_on_charts p ν V hV
    (fun W hW ↦ isIso_app_fromSmoothLocusNormalization p hW) S hS U hU hmem hsep).2
  dsimp only
  rw [curveGeometricGenus_eq_normalization_of_isAlgClosed p]
  refine (reducedCurvePicardTorsion_bound_and_eq p hdim ℓ hℓ).2.2.trans (hd.trans ?_)
  have hs (x : X) : x ∈ S ↔ x ∉ V := by
    change x ∈ (S : Set X) ↔ _
    rw [hS, Set.mem_compl_iff]
    exact Iff.rfl
  have hc (x : X) (hx : x ∈ S) := hcriterion k p hdim' x ((hs x).mp hx)
    (hcl x ((hs x).mp hx)) (hU x hx) (hmem x hx)
    (fun y hy hyn ↦ hsep x hx y ((hs y).mpr hyn) hy)
  constructor
  · intro h x
    by_cases hx : x ∈ V
    · exact Or.inl (Scheme.Hom.mem_smoothLocus.mp hx)
    · let hxS := (hs x).mpr hx
      exact Or.inr ((hc x hxS).mp (h x hxS))
  · intro h x hx
    exact (hc x hx).mpr ((h x).resolve_left fun he ↦
      (hs x).mp hx (Scheme.Hom.mem_smoothLocus.mpr he))

end Langlands.AbelianScheme
