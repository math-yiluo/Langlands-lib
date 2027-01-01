import Langlands.Stabilization.Local.WeightedPadic.ApartmentFaceFrame
import Langlands.Stabilization.Local.WeightedPadic.ApartmentChamberGeometryProof
import Langlands.LinearAlgebra.GMFamilyCoarseFamilies
import Langlands.LinearAlgebra.GMFamilySliceVertices

/-! # Restriction of chamber heights to a face Levi -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj RealInnerProductSpace TensorProduct

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace Endoscopy Endoscopy.SimultaneousTransfer
  BruhatTits.Cartan BruhatTits.DynamicUnipotentContainment GMFamily ApartmentChamberFrame
open scoped Endoscopy.SimultaneousTransfer.PointInstances

namespace ApartmentFaceFrame
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X Y N : SourceSpace F} {P : SourceLevi X N}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ X.G} {t : T.toGrp ⟶ N.G}
  {A : BasedApartmentAction N.α t} {n k : ℕ} {D : RationalApartmentMetric X.α i n}
  {U : RationalFixedApartment D A.σ k} (C : ApartmentChambers P A U)
  (Q : SourceLevi Y N) {s : T.toGrp ⟶ Y.G} {j : Y.G ⟶ X.G}
  (hs : IsMaximalSplitTorus s) (ht : t ≫ Q.L.levi ≫ Q.L.incl = s) (hi : s ≫ j = i)
  (z : apartmentCenter t U.f) {ζ : cocharacterLattice T} (hz : U.f z.val = 1 ⊗ₜ[ℤ] ζ)
  (hj : (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy j)

include ht in
private theorem correct (A : BasedApartmentAction N.α t) :
    s ≫ Y.α.hom ≫ (Y.G.innerIso (Q.L.chart.j A.g)).hom = CommGroupScheme.groupHom A.σ.hom ≫ s := by
  change s ≫ (adjointAt Y.α (Q.L.chart.j A.g)).hom = _
  rw [← ht, Category.assoc, ← Q.L.leviSquare, ← Category.assoc]
  have h : t ≫ (adjointAt N.α A.g).hom = CommGroupScheme.groupHom A.σ.hom ≫ t := A.compat
  rw [h, Category.assoc]

include C hi hz hj in
private theorem image : ApartmentRootImage s U.f (leviRoots U.R (posSet U.R z.val)) := by
  have hr := relativeRoots_centralizer_factor dynamicLie i s j hi ζ hj
  intro r
  rw [mem_leviRoots_posSet C.frame.roots]
  have he (χ) : ⟪apartmentRoot U.f χ, z.val⟫ = 0 ↔ latticePairing T χ ζ = 0 := by
    rw [inner_apartmentRoot, hz, eval_tmul, one_mul, Int.cast_eq_zero]
  constructor
  · rintro ⟨hr', h⟩
    obtain ⟨χ, hχ, rfl⟩ := (C.projected.image _).mp hr'
    exact ⟨χ, by rw [hr]; exact ⟨hχ, (he χ).mp h⟩, rfl⟩
  · rintro ⟨χ, hχ, rfl⟩
    rw [hr] at hχ
    exact ⟨(C.projected.image _).mpr ⟨χ, hχ.1, rfl⟩, (he χ).mpr hχ.2⟩

include C hs ht hi hz hj in
private theorem kernel (m : rationalPoints N.G) :
    (C.frame.height m).val ∈ (faceSpace U.R (apartmentCenter t U.f) (posSet U.R z.val))ᗮ ↔
      (Weighted.twistedHeight Y.α).height (Q.L.chart.i m) = 0 := by
  rw [faceSpace_posSet_eq C.frame.roots C.frame.flat z.property, ← center_eq_leviSpaceOf U hi ζ hj hz]
  let := hs.isSplitSubtorus.mono
  obtain ⟨d, hd, hper⟩ := characterRestrict_periodic Y.D.finiteOrder
  have hk := (fixedCentralProjection s Y.D.reductive hs Y.α A.σ _ (correct Q ht A) d hd hper).2
    D.e (invariant D j hi) (U.f (C.frame.height m).val) ((U.fixed _).mpr ⟨_, rfl⟩)
  have he (χ : Weighted.FixedCharacter Y.α) : restrictionEvaluation s (U.f (C.frame.height m).val) χ.val =
      ((Weighted.twistedHeight Y.α).height (Q.L.chart.i m)).val χ := by
    rw [Weighted.twistedHeight_val, Q.L.points, ← localHeight_restrict, ← ht, eval_comp,
      C.projected.height]
    exact C.projection.evaluate _ (Weighted.leviFixedCharacter Q.L χ)
  constructor
  · intro hm
    apply Subtype.ext
    funext χ
    rw [← he]
    apply hk.mpr _ χ
    intro y hy hf
    obtain ⟨w, rfl⟩ := (U.fixed _).mp hf
    rw [U.metric]
    exact hm w hy
  · intro hm w hw
    rw [← U.metric]
    apply hk.mp _ _ hw ((U.fixed _).mpr ⟨_, rfl⟩)
    intro χ
    rw [he, hm]
    rfl

include C hs ht hi hz hj in
private theorem direction :
    ∃ c ∈ Subgroup.center (rationalPoints N.G), rationalPoints.mapEquiv N.α c = c ∧
      Q.L.chart.i c ∈ Subgroup.center (rationalPoints Y.G) ∧
      posSet U.R (C.frame.height c).val = posSet U.R z.val := by
  have hf : cocharacterRealCongr A.σ (1 ⊗ₜ[ℤ] ζ) = 1 ⊗ₜ[ℤ] ζ := (U.fixed _).mpr ⟨_, hz⟩
  have hc : (1 : ℝ) ⊗ₜ[ℤ] ζ ∈ relativeCentralDirections t := hz ▸
    (show U.f z.val ∈ relativeCentralDirections t from z.property)
  have hy : (1 : ℝ) ⊗ₜ[ℤ] ζ ∈ relativeCentralDirections s := by
    rw [← hz]
    change z.val ∈ apartmentCenter s U.f
    rw [center_eq_leviSpaceOf U hi ζ hj hz]
    exact (isRegular_leviSpaceOf (R := U.R) z.val).1
  obtain ⟨hn, hfix⟩ := central_fixed_of_tmul N.D.reductive C.projected.leviMaximal A.compat one_ne_zero hc hf
  have hcen := (central_fixed_of_tmul Y.D.reductive hs (correct Q ht A) one_ne_zero hy hf).1
  obtain ⟨b, hb⟩ := expanding F
  refine ⟨_, chamberPoint_central hn b, chamberPoint_fixed hfix b, ?_, ?_⟩
  · have he : Q.L.chart.i (chamberPoint t ζ b) = chamberPoint s ζ b := by
      rw [Q.L.points, ← ht, chamberPoint, chamberPoint, cocharPointHom_apply, cocharPointHom_apply,
        cocharPoint_eq, cocharPoint_eq]
      simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
    rw [he]
    exact chamberPoint_central hcen b
  · let r := Real.log (LocalField.residueNormalizedAbsoluteValue F (b : F))
    have he : C.frame.height (chamberPoint t ζ b) = r • z := by
      apply C.frame.separates
      intro χ
      rw [ChamberFrame.height, C.frame.evaluate, chamberPoint_height, map_smul, smul_eq_mul,
        C.geometry.pair, hz, eval_tmul, one_mul]
    rw [he, Submodule.coe_smul_of_tower]
    apply Finset.filter_congr
    intro α _
    rw [real_inner_smul_right, mul_pos_iff_of_pos_left (show 0 < r from Real.log_pos hb)]

end ApartmentFaceFrame

open ApartmentFaceFrame

/-- Use the same height projection on the smaller root system. -/
theorem apartmentFaceFrame : ApartmentFaceFrameStatement := by
  intro F _ _ _ _ X Y N P T i t A n k D U C Q s j hs ht hi z ζ hz hj
  let S := posSet U.R z.val
  have hS : S ∈ faces U.R (apartmentCenter t U.f) := mem_faces_iff.mpr ⟨z, z.property, rfl⟩
  have h := kernel C Q hs ht hi z hz hj
  have ha := isLeviSpace_leviRoots_of_mem_faces C.frame.roots C.frame.flat hS
  have hc : faceSpace U.R (apartmentCenter t U.f) S = centralSpace (leviRoots U.R S) :=
    inf_eq_right.mpr (centralSpace_le_of_levi ha)
  let J : ChamberFrame Q (leviRoots U.R S) (apartmentCenter t U.f) := {
    roots := isRootSet_leviRoots C.frame.roots hS
    flat := ha
    project := C.frame.project
    pair := C.frame.pair
    evaluate := C.frame.evaluate
    separates := C.frame.separates
    spans := C.frame.spans
    relative := fun m => by
      rw [← h m]
      change (C.frame.height m).val ∈ _ ↔ (C.frame.height m).val ∈ (faceSpace _ _ S)ᗮ
      rw [hc]
      exact ⟨fun hx => hx.2, fun hx => ⟨(C.frame.height m).property, hx⟩⟩ }
  exact ⟨⟨J, fun _ => rfl, hs, C.projected.leviMaximal, ht, ApartmentFaceFrame.image C hi z hz hj,
    C.projected.positive, C.projected.correction, C.projected.height⟩, h, direction C Q hs ht hi z hz hj⟩

end Langlands.Stabilization.Local.WeightedPadic
