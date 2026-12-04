import Langlands.AbelianScheme.RegularModel.CurveGeometricGenusComparison
import Langlands.AbelianScheme.RegularModel.CurvePicardGeometricEqualityStatement
import Langlands.AbelianScheme.RegularModel.CurvePicardTorsionBoundProof
import Langlands.AlgebraicGeometry.Picard.ProperPicardFieldExtension
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import WeilConjectures.AlgebraicGeometry.Cohomology.Affine.AffineMorphism
import WeilConjectures.AlgebraicGeometry.FieldBaseChangeDimension

/-! # Picard rank equality on the geometric fibre: proof -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

private theorem picardTorsion_rank_le_of_map_injective
    {Y Z : Scheme.{u}} (f : Y ⟶ Z) (ℓ : ℕ) [Fact ℓ.Prime]
    (hinj : Function.Injective (Scheme.Pic.mapHom f)) :
    let A := AddSubgroup.torsionBy (Additive Z.Pic) (ℓ : ℤ)
    let B := AddSubgroup.torsionBy (Additive Y.Pic) (ℓ : ℤ)
    let : Module (ZMod ℓ) A := AddSubgroup.torsionBy.zmodModule
    let : Module (ZMod ℓ) B := AddSubgroup.torsionBy.zmodModule
    Module.Finite (ZMod ℓ) B →
      Module.finrank (ZMod ℓ) A ≤ Module.finrank (ZMod ℓ) B := by
  let A := AddSubgroup.torsionBy (Additive Z.Pic) (ℓ : ℤ)
  let B := AddSubgroup.torsionBy (Additive Y.Pic) (ℓ : ℤ)
  let : Module (ZMod ℓ) A := AddSubgroup.torsionBy.zmodModule
  let : Module (ZMod ℓ) B := AddSubgroup.torsionBy.zmodModule
  change Module.Finite (ZMod ℓ) B → Module.finrank (ZMod ℓ) A ≤ Module.finrank (ZMod ℓ) B
  intro hfinite
  let : Module.Finite (ZMod ℓ) B := hfinite
  let φ : Additive Z.Pic →+ Additive Y.Pic := (Scheme.Pic.mapHom f).toAdditive
  let φtors : A →+ B := (φ.comp A.subtype).codRestrict B fun v ↦
    AddSubgroup.torsionBy.nsmul_iff.mpr (by
      change ℓ • φ v.val = 0
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp v.2, map_zero])
  refine LinearMap.finrank_le_finrank_of_injective (f := φtors.toZModLinearMap ℓ) ?_
  intro v w h
  apply Subtype.ext
  change v.val.toMul = w.val.toMul
  exact hinj (congrArg (fun z : B ↦ z.val.toMul) h)

private theorem picard_mapHom_injective_of_isIso {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    [IsIso f] : Function.Injective (Scheme.Pic.mapHom f) := by
  have h : Function.LeftInverse (Scheme.Pic.mapHom (inv f)) (Scheme.Pic.mapHom f) := by
    intro L
    simp only [Scheme.Pic.mapHom_apply, ← Scheme.Pic.map_comp, IsIso.inv_hom_id, Scheme.Pic.map_id]
  exact h.injective

private theorem arithmeticGenus_reduction_eq {k : Type u} [Field k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsReduced Y] :
    let Z := Y.nilradical.subscheme
    let : Z.Over (Spec (.of k)) := ⟨Y.nilradical.subschemeι ≫ p⟩
    let : Y.Over (Spec (.of k)) := ⟨p⟩
    Scheme.arithmeticGenus k Z = Scheme.arithmeticGenus k Y := by
  let Z := Y.nilradical.subscheme
  let : Z.Over (Spec (.of k)) := ⟨Y.nilradical.subschemeι ≫ p⟩
  let : Y.Over (Spec (.of k)) := ⟨p⟩
  let i := Y.nilradical.subschemeι
  let : IsIso i := (Scheme.isIso_subschemeι_iff_eq_bot _).mpr Scheme.nilradical_eq_bot
  let : i.IsOver (Spec (.of k)) := ⟨rfl⟩
  let M := SheafOfModules.unit Y.ringCatSheaf
  let : M.IsQuasicoherent := SheafOfModules.isQuasicoherent_unit (R := Y.ringCatSheaf)
  change Scheme.arithmeticGenus k Z = Scheme.arithmeticGenus k Y
  exact (Scheme.Modules.finrankH_congr k (Scheme.Modules.pullbackObjUnitIso i).symm 1).trans
    (Scheme.Modules.finrankH_pullback_of_isIso i M 1)

/-- For a geometrically reduced proper scheme over a field, the geometric genus of its
base change to the algebraic closure, computed over the algebraic closure, equals the
geometric genus of its reduction over the original field. -/
theorem curveGeometricGenus_baseChange_eq_reduction {k : Type u} [Field k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsProper p] [GeometricallyReduced p] :
    curveGeometricGenus (pullback.snd p (Spec.algebraMap k (AlgebraicClosure k))) =
      curveGeometricGenus (Y.nilradical.subschemeι ≫ p) := by
  let L := AlgebraicClosure k
  let t := Spec.algebraMap k L
  let i := Y.nilradical.subschemeι
  let q := pullback.snd p t
  let q' := pullback.snd (i ≫ p) t
  have : IsReduced Y := GeometricallyReduced.geometrically_isReduced (𝟙 (Spec (.of k)))
    (𝟙 Y) p IsPullback.of_id_fst
  have : IsIso i := (Scheme.isIso_subschemeι_iff_eq_bot _).mpr Scheme.nilradical_eq_bot
  have : GeometricallyReduced (i ≫ p) := GeometricallyReduced.comp_of_etale i p
  have : IsReduced (pullback p t) := GeometricallyReduced.geometrically_isReduced t
    (pullback.fst p t) q (IsPullback.of_hasPullback p t)
  have : IsProper q := inferInstanceAs (IsProper (pullback.snd p t))
  have : IsProper q' := inferInstanceAs (IsProper (pullback.snd (i ≫ p) t))
  have : LocallyOfFinitePresentation q :=
    Langlands.AlgebraicGeometry.NoetherianValuativeCriterion.locallyOfFinitePresentation_of_isNoetherianRing q
  have : LocallyOfFinitePresentation q' :=
    Langlands.AlgebraicGeometry.NoetherianValuativeCriterion.locallyOfFinitePresentation_of_isNoetherianRing q'
  have : IsNoetherian (pullback p t) := isNoetherian_of_locallyOfFiniteType q
  have : IsNoetherian (pullback (i ≫ p) t) := isNoetherian_of_locallyOfFiniteType q'
  have h₁ := curveGeometricGenus_eq_normalization_of_isAlgClosed q
  have h₃ := curveGeometricGenus_eq_normalization_of_geometricallyReduced (i ≫ p)
  dsimp only at h₁ h₃
  refine h₁.trans (Eq.trans ?_ h₃.symm)
  let e : pullback (i ≫ p) t ≅ pullback p t :=
    asIso (pullback.map (i ≫ p) t p t i (𝟙 _) (𝟙 _) (by simp) (by simp))
  have heq : q' ≫ (Iso.refl (Spec (.of L))).hom = e.hom ≫ q := by
    simp [e, q, q']
  obtain ⟨n, hn⟩ := exists_smoothLocusNormalizationIso_of_iso_square q' q e (Iso.refl _) heq
  let ROver : (smoothLocusNormalization q').Over (Spec (.of L)) :=
    ⟨fromSmoothLocusNormalization q' ≫ q'⟩
  let NOver : (smoothLocusNormalization q).Over (Spec (.of L)) :=
    ⟨fromSmoothLocusNormalization q ≫ q⟩
  have hnOver : @Scheme.Hom.IsOver _ _ n.hom (Spec (.of L)) ROver NOver := by
    constructor
    change n.hom ≫ fromSmoothLocusNormalization q ≫ q = fromSmoothLocusNormalization q' ≫ q'
    have hq : e.hom ≫ q = q' := by simpa using heq.symm
    rw [← Category.assoc]
    change (n.hom ≫ q.smoothLocus.ι.fromNormalization) ≫ q = _
    rw [hn, Category.assoc, hq]
  exact (@arithmeticGenus_eq_of_iso_over_field L _ _ _ ROver NOver n hnOver).symm

/-- The sharp rank criterion on the algebraic-closure fibre: Picard torsion injects
under the field extension, and the arithmetic and geometric genera agree on both
sides. -/
theorem curvePicardGeometricEquality_of_curvePicardTorsionBound
    (hBound : CurvePicardTorsionBoundStatement.{u}) :
    CurvePicardGeometricEqualityStatement.{u} := by
  intro k _ Y p _ ℓ _ hdim hgr hgc hℓ
  let Z := Y.nilradical.subscheme
  let r := Y.nilradical.subschemeι ≫ p
  let : IsProper r := inferInstanceAs (IsProper (Y.nilradical.subschemeι ≫ p))
  let : Z.Over (Spec (.of k)) := ⟨r⟩
  let A := AddSubgroup.torsionBy (Additive Z.Pic) (ℓ : ℤ)
  let : Module (ZMod ℓ) A := AddSubgroup.torsionBy.zmodModule
  let L := AlgebraicClosure k
  let b := Spec.algebraMap k L
  let P : Scheme := pullback p b
  let a := pullback.fst p b
  let q := pullback.snd p b
  change Scheme.arithmeticGenus k Z + curveGeometricGenus r ≤ Module.finrank (ZMod ℓ) A →
    ∀ y : P, (q.stalkMap y).hom.FormallySmooth ∨ IsMulticrossPoint q y
  intro hrank
  let i := Y.nilradical.subschemeι
  let : IsReduced Y := hgr.geometrically_isReduced (𝟙 (Spec (.of k))) (𝟙 Y) p
    IsPullback.of_id_fst
  let : IsIso i := (Scheme.isIso_subschemeι_iff_eq_bot _).mpr Scheme.nilradical_eq_bot
  let : Y.Over (Spec (.of k)) := ⟨p⟩
  let : IsProper (Y ↘ Spec (.of k)) := ‹IsProper p›
  let : P.Over (Spec (.of L)) := ⟨q⟩
  let B := AddSubgroup.torsionBy (Additive P.Pic) (ℓ : ℤ)
  let : Module (ZMod ℓ) B := AddSubgroup.torsionBy.zmodModule
  have hPdim : topologicalKrullDim P = 1 := (topologicalKrullDim_pullback_eq_of_field p b).trans hdim
  have hpb : IsPullback a q p b := IsPullback.of_hasPullback p b
  have hred : IsReduced P := hgr.geometrically_isReduced b a q hpb
  have hconn : ConnectedSpace P := hgc.geometrically_connectedSpace b a q hpb
  have hℓ' : (ℓ : L) ≠ 0 := by
    intro h
    apply hℓ
    exact (algebraMap k L).injective (by simpa only [map_natCast, map_zero] using h)
  obtain ⟨hfinite, hle, hcriterion⟩ := hBound L P q ℓ hPdim.le hℓ'
  have harr : Scheme.arithmeticGenus L P = Scheme.arithmeticGenus k Z :=
    (Scheme.arithmeticGenus_pullback L).trans (arithmeticGenus_reduction_eq p).symm
  have hg := curveGeometricGenus_baseChange_eq_reduction p
  have hinj : Function.Injective (Scheme.Pic.mapHom (a ≫ inv i)) := by
    intro L₁ L₂ h
    apply picard_mapHom_injective_of_isIso (inv i)
    exact Langlands.AlgebraicGeometry.Picard.injective_pic_map_fieldExtension_of_isProper p
      (by simpa only [Scheme.Pic.mapHom_apply, Scheme.Pic.map_comp] using h)
  have hPA := picardTorsion_rank_le_of_map_injective (a ≫ inv i) ℓ hinj hfinite
  have hsharp : Scheme.arithmeticGenus L P + curveGeometricGenus q ≤
      Module.finrank (ZMod ℓ) B := by
    rw [harr, hg]
    exact hrank.trans hPA
  exact (hcriterion (inferInstance : IsAlgClosed L) hred hconn hPdim).mp (le_antisymm hle hsharp)

/-- For a geometrically reduced and geometrically connected proper curve, a sharp lower
bound for Picard torsion of the reduction forces the algebraic-closure fibre to have
only smooth and multicross points. -/
theorem curvePicardGeometricEquality : CurvePicardGeometricEqualityStatement.{u} :=
  curvePicardGeometricEquality_of_curvePicardTorsionBound curvePicardTorsionBound

end Langlands.AbelianScheme
