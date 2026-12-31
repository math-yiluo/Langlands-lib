import Langlands.Stabilization.Local.WeightedPadic.IntegralChamberRay
import Langlands.Stabilization.Local.WeightedPadic.ChamberSeparation
import Langlands.Stabilization.Local.WeightedPadic.ChamberRealization
import Langlands.Endoscopy.Weighted.FaceLeviProof

/-! # Rational chamber representatives and contraction from projected heights -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry TensorProduct Filter
open scoped CategoryTheory.MonObj Topology RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace Endoscopy Endoscopy.SimultaneousTransfer GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe b
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {B : Type b} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {R : Finset B} {a : Submodule ℝ B}

/-- The heights in a frame meet every open chamber in the Levi flat. -/
theorem ChamberFrame.exists_regular_height (D : ChamberFrame L R a) (U : ↥(parabolics R a)) :
    ∃ m, IsRegular R a (D.height m).val ∧ posSet R (D.height m).val = U.val := by
  let Λ : AddSubgroup a := {
    carrier := Set.range D.height
    zero_mem' := ⟨1, by simp [height]⟩
    add_mem' := by
      rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
      exact ⟨m * n, D.height_mul m n⟩
    neg_mem' := by
      rintro _ ⟨m, rfl⟩
      exact ⟨m⁻¹, by simp [height]⟩ }
  obtain ⟨p, hp, he⟩ := mem_parabolics_iff.mp U.property
  have hspan : Submodule.span ℝ (Λ : Set a) = ⊤ := D.spans
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Endoscopy.Weighted.exists_mem_inner_mul_pos Λ
    (R.image (restrictedRoot a)) (h := (⟨p, hp.1⟩ : a)) (by rw [hspan]; trivial)
  have hsign (α) (hα : α ∈ R) (hne : restrictedRoot a α ≠ 0) :
      0 < ⟪α, (D.height m).val⟫ * ⟪α, p⟫ := by
    have h := hm _ (Finset.mem_image_of_mem (restrictedRoot a) hα)
    rw [inner_restrictedRoot_subtype, inner_restrictedRoot_subtype] at h
    exact h (hp.2 α hα hne)
  refine ⟨m, ⟨(D.height m).property, fun α hα hne => ?_⟩, ?_⟩
  · exact left_ne_zero_of_mul (hsign α hα hne).ne'
  rw [he]
  apply Finset.filter_congr
  intro α hα
  by_cases h : restrictedRoot a α = 0
  · have hz := (restrictedRoot_eq_zero_iff_forall_inner _ _).mp h
    rw [hz _ (D.height m).property, hz p hp.1]
  · exact ⟨fun hx => pos_of_mul_pos_right (hsign α hα h) hx.le,
      fun hp' => pos_of_mul_pos_left (hsign α hα h) hp'.le⟩

variable {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {σ : T ≅ T} {d : ℕ}

/-- Compatibility of a chamber frame with a fixed central projection on
an apartment containing the given Levi torus. -/
structure ProjectedChambers (D : ChamberFrame L R a) (i : T.toGrp ⟶ X.G) (t : T.toGrp ⟶ M.G)
    (f : B →ₗ[ℝ] V T) (P : FixedCentralProjection t M.α σ d) : Prop where
  maximal : IsMaximalSplitTorus i
  leviMaximal : IsMaximalSplitTorus t
  ambient : t ≫ L.L.levi ≫ L.L.incl = i
  image : ApartmentRootImage i f R
  positive : 0 < d
  correction : ∃ g : rationalPoints M.G,
    t ≫ M.α.hom ≫ (M.G.innerIso g).hom = CommGroupScheme.groupHom σ.hom ≫ t
  height : ∀ m, f (D.height m).val = P.height m

namespace ProjectedChambers
variable {D : ChamberFrame L R a} {i : T.toGrp ⟶ X.G} {t : T.toGrp ⟶ M.G}
  {f : B →ₗ[ℝ] V T} {P : FixedCentralProjection t M.α σ d} (C : ProjectedChambers D i t f P)

private theorem parameter (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    ∃ b : Fˣ, LocalField.residueNormalizedAbsoluteValue F (b : F) =
      (LocalField.residueCardinality F : ℝ) := by
  refine ⟨(Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F))⁻¹, ?_⟩
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀,
    LocalField.residueNormalizedAbsoluteValue_uniformizer, zpow_neg_one, inv_inv]

include C

/-- A fixed central cocharacter realizes the signs of any projected height,
with a single positive multiplier for all fixed character coordinates. -/
theorem ray (m : rationalPoints M.G) :
    ∃ (k : ℕ) (ξ : cocharacterLattice T), 0 < k ∧
      IsCentral (CommGroupScheme.groupHom ξ ≫ t) ∧
      (CommGroupScheme.groupHom ξ ≫ t) ≫ M.α.hom = CommGroupScheme.groupHom ξ ≫ t ∧
      RealizesRootSet i f (posSet R (D.height m).val) ξ ∧
      ∀ χ : Weighted.FixedCharacter M.α, (k : ℝ) * (localHeight M.G m).toAdd χ.val =
        Real.log (LocalField.residueCardinality F : ℝ) *
          (latticePairing T (rationalCharacters.equivCharacterLattice T
            (characterRestrict t χ.val)) ξ : ℝ) := by
  obtain ⟨k, ξ, hk, he⟩ := P.integral_ray M.D.reductive C.leviMaximal C.positive m
  obtain ⟨g, hg⟩ := C.correction
  have hc : 0 < Real.log (LocalField.residueCardinality F : ℝ) :=
    Real.log_pos (by exact_mod_cast LocalField.residueCardinality_gt_one F)
  obtain ⟨hz, hf⟩ := central_fixed_of_tmul M.D.reductive C.leviMaximal hg hc.ne' (ξ := ξ)
    (by rw [he]; exact (relativeCentralDirections t).smul_mem _ (P.central _))
    (by rw [he, map_smul, FixedCentralProjection.height, P.fixed])
  refine ⟨k, ξ, hk, hz, hf, ?_, ?_⟩
  · intro α hα
    have hα' : apartmentRoot f α ∈ R := (C.image _).mpr ⟨α, hα, rfl⟩
    rw [mem_posSet, and_iff_right hα', inner_apartmentRoot, C.height]
    have h := congrArg (eval T α) he
    rw [eval_tmul, map_smul, smul_eq_mul] at h
    rw [← Int.cast_pos (R := ℝ), ← mul_pos_iff_of_pos_left hc, h,
      mul_pos_iff_of_pos_left (by exact_mod_cast hk : 0 < (k : ℝ))]
  · intro χ
    have h := congrArg (fun x => BruhatTits.Cartan.restrictionEvaluation t x χ.val) he
    rw [map_smul, AddMonoidHom.smul_apply, smul_eq_mul, FixedCentralProjection.height,
      P.evaluate _ χ, BruhatTits.Cartan.restrictionEvaluation_apply, eval_tmul] at h
    exact h.symm

/-- Fixed central rational points meet every open chamber. -/
theorem chambers (U : ↥(parabolics R a)) :
    ∃ m ∈ Subgroup.center (rationalPoints M.G), rationalPoints.mapEquiv M.α m = m ∧
      IsRegular R a (D.height m).val ∧ posSet R (D.height m).val = U.val := by
  obtain ⟨m, hm, he⟩ := D.exists_regular_height U
  obtain ⟨k, ξ, hk, hz, hf, _, hp⟩ := C.ray m
  obtain ⟨b, hb⟩ := parameter F
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hscale : D.height (chamberPoint t ξ b) = (k : ℝ) • D.height m := by
    apply D.separates
    intro χ
    rw [map_smul, smul_eq_mul, ChamberFrame.height, ChamberFrame.height, D.evaluate, D.evaluate,
      chamberPoint_height, hb, hp]
  refine ⟨_, chamberPoint_central hz b, chamberPoint_fixed hf b, ?_⟩
  rw [hscale, Submodule.coe_smul_of_tower, ← he]
  refine ⟨⟨a.smul_mem _ hm.1, fun α hα hne => ?_⟩, ?_⟩
  · rw [real_inner_smul_right]
    exact mul_ne_zero hk'.ne' (hm.2 α hα hne)
  · apply Finset.filter_congr
    intro α _
    rw [real_inner_smul_right, mul_pos_iff_of_pos_left hk']

/-- For a chamber model, its radical consists exactly of the points contracted
by inverse conjugation by any fixed central point of that chamber. -/
theorem contracts {m : rationalPoints M.G} (hm : m ∈ Subgroup.center (rationalPoints M.G))
    (hfm : rationalPoints.mapEquiv M.α m = m)
    {U : Finset B} (he : posSet R (D.height m).val = U)
    {ψ : cocharacterLattice T} (hs : RealizesRootSet i f U ψ)
    {A : SchemeParabolic X M (L.L.levi ≫ L.L.incl) L.L.z}
    (hA : A.IsDynamic (CommGroupScheme.groupHom ψ ≫ i)) (u : rationalPoints X.G) :
    u ∈ A.points ↔
      Tendsto (fun n : ℕ => (L.L.chart.i m)⁻¹ ^ n * u * (L.L.chart.i m) ^ n) atTop (𝓝 1) := by
  obtain ⟨k, ξ, hk, hz, hf, hξ, hp⟩ := C.ray m
  obtain ⟨b, hb⟩ := parameter F
  rw [he] at hξ
  rw [hA.points, hs.unipotent_eq hξ X.D.reductive C.maximal]
  exact central_contraction L C.ambient hz hf (b := b)
    (by rw [hb]; exact_mod_cast LocalField.residueCardinality_gt_one F) hm hfm hk
    (by rw [hb]; exact hp) u

end ProjectedChambers
end Langlands.Stabilization.Local.WeightedPadic
