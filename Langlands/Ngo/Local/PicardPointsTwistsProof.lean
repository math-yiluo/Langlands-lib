import Langlands.Ngo.Local.PicardPointsTwists

/-! # Comparison through the common quotient of generic points -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.GaloisPointComparison Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Local
open Counting

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem section_surj_iso {S T : Scheme.{u}} (b : T ⟶ S) [IsIso b] (G : GroupScheme S) :
    Function.Surjective (baseChangeSectionHom b G) := by
  intro x
  let y := baseChangeBasePointsEquiv b G x
  let s : Over.mk (𝟙 S) ⟶ G.X := Over.homMk (inv b ≫ y.left) (by
    rw [Category.assoc, Over.w]
    exact IsIso.inv_hom_id b)
  refine ⟨s, (baseChangeBasePointsEquiv b G).injective ?_⟩
  apply Over.OverMorphism.ext
  rw [baseChangeBasePointsEquiv_left, baseChangeSectionHom_fst]
  change b ≫ inv b ≫ y.left = y.left
  rw [IsIso.hom_inv_id_assoc]

private theorem integral_iso {R A L : Type u} [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [Field L] [Algebra R L] [IsFractionRing R L]
    [Algebra A L] [IsFractionRing A L] {G : GroupScheme (Spec (CommRingCat.of L))}
    (M : IntegralModel R L G) (b : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R))
    [IsIso b] (hb : Spec.algebraMap A L ≫ b = Spec.algebraMap R L) :
    (M.baseChangeModel b hb).integralPoints = M.integralPoints := by
  have h (x : M.integralSections) :
      (M.baseChangeModel b hb).integralPointMap (baseChangeSectionHom b M.group x) =
        M.integralPointMap x := by
    let q := Spec.algebraMap A L
    let r := Spec.algebraMap R L
    have he : baseChangeSectionHom q ((baseChange b).obj M.group)
        (baseChangeSectionHom b M.group x) ≫
        (Descent.pullbackComparison b q r hb M.group).hom.hom.hom =
        baseChangeSectionHom r M.group x := by
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · rw [Over.comp_left, Category.assoc, Descent.pullbackComparison_hom_fst,
          ← Category.assoc, baseChangeSectionHom_fst, Category.assoc,
          baseChangeSectionHom_fst, baseChangeSectionHom_fst, ← Category.assoc, hb]
      · exact (Over.w _).trans (Over.w _).symm
    change _ ≫ (Descent.pullbackComparison b q r hb M.group).hom.hom.hom ≫
      M.genericIso.hom.hom.hom = _
    rw [← Category.assoc]
    exact congrArg (fun t => t ≫ M.genericIso.hom.hom.hom) he
  ext z
  rw [IntegralModel.mem_integralPoints, IntegralModel.mem_integralPoints]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := section_surj_iso b M.group y
    exact ⟨x, (h x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, h x⟩

private theorem loops_natural {K : Type u} [Field K]
    {T : GroupScheme (Spec (CommRingCat.of (LaurentSeries K)))}
    {M N : IntegralModel (PowerSeries K) (LaurentSeries K) T}
    (i : M.Hom N (𝟙 T)) (x : rationalPoints T) :
    rationalLoopEquiv M x ≫ i.hom.hom.hom = rationalLoopEquiv N x := by
  let a := Spec.algebraMap (PowerSeries K) (LaurentSeries K)
  have h : M.genericIso.inv ≫ (baseChange a).map i.hom = N.genericIso.inv := by
    apply (cancel_mono N.genericIso.hom).mp
    rw [Category.assoc, i.generic_comm, Category.comp_id, Iso.inv_hom_id, Iso.inv_hom_id]
  have e : baseChangeBasePointsEquiv a M.group (x ≫ M.genericIso.inv.hom.hom) ≫
      i.hom.hom.hom = baseChangeBasePointsEquiv a N.group (x ≫ N.genericIso.inv.hom.hom) := by
    rw [← baseChangeBasePointsEquiv_comp, Category.assoc]
    change baseChangeBasePointsEquiv a N.group
      (x ≫ (M.genericIso.inv ≫ (baseChange a).map i.hom).hom.hom) = _
    rw [h]
  apply Over.OverMorphism.ext
  rw [Over.comp_left]
  change (𝟙 _ ≫ (baseChangeBasePointsEquiv a M.group (x ≫ M.genericIso.inv.hom.hom)).left) ≫
      i.hom.hom.hom.left = 𝟙 _ ≫
      (baseChangeBasePointsEquiv a N.group (x ≫ N.genericIso.inv.hom.hom)).left
  rw [Category.assoc, ← Over.comp_left, e]

set_option maxHeartbeats 2000000 in
theorem picardPointsTwists : PicardPointsTwistsStatement.{u} := by
  intro K F _ _ _ _ _ _ _ J b _ hb M _ _
  let G := geometricModel b hb M
  let v := Counting.picardClass M (LaurentSeries K)
  have hv : v.ker = G.integralPoints := by
    change v.ker = ((M.baseChangeValued (LaurentSeries K)).baseChangeModel b hb).integralPoints
    rw [integral_iso]
    ext x
    exact picardClass_eq_one M (LaurentSeries K) x
  let L := picardLaw (k := CommRingCat.of K) G.group
  let := L.group (CommAlgCat.of K K)
  let e := (valuationEquiv G L v (picardClass_surjective M (LaurentSeries K)) hv).symm
  have he : MatchesPicardPoints b hb M e := by
    intro x
    exact (e.symm_apply_eq.mp (valuationEquiv_rational G L v
      (picardClass_surjective M (LaurentSeries K)) hv x)).symm
  refine ⟨e, he, ?_, ?_⟩
  · intro e' he'
    apply MulEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := picardClass_surjective M (LaurentSeries K) y
    exact (he' x).trans (he x).symm
  intro N _ _ i
  let j := geometricModelMap b hb M N i
  have hle : (M.baseChangeValued (LaurentSeries K)).integralPoints ≤
      (N.baseChangeValued (LaurentSeries K)).integralPoints := by
    rw [← integral_iso _ b hb, ← integral_iso (N.baseChangeValued (LaurentSeries K)) b hb]
    intro x hx
    simpa [rationalPoints.map] using! j.map_mem_integralPoints hx
  let p : PicardPoints M (LaurentSeries K) →* PicardPoints N (LaurentSeries K) :=
    QuotientGroup.map _ _ (MonoidHom.id _) hle
  refine ⟨p, ⟨fun _ => rfl, ?_, ?_⟩, ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := picardClass_surjective N (LaurentSeries K) z
    exact ⟨Counting.picardClass M (LaurentSeries K) x, rfl⟩
  · intro e' he' z
    obtain ⟨x, rfl⟩ := picardClass_surjective M (LaurentSeries K) z
    change e' (Counting.picardClass N (LaurentSeries K) x) = _
    rw [he' x, he x]
    have h := isLoopMap_mapGroupOfTwists j.hom (CommAlgCat.of K K) (rationalLoopEquiv G x)
    rw [loops_natural j x] at h
    exact h.symm
  · intro p' hp'
    apply MonoidHom.ext
    intro z
    obtain ⟨x, rfl⟩ := picardClass_surjective M (LaurentSeries K) z
    exact hp'.1 x

end Langlands.Ngo.Local
