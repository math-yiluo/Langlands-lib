import Langlands.Endoscopy.Weighted.PinnedWordSignMatrix
import Langlands.Endoscopy.Weighted.PinnedWordSign
import Langlands.Endoscopy.Weighted.FacetWordIntegrality
import Langlands.GroupScheme.SplitExistence.ChevalleyLieConstruction
import Langlands.GroupScheme.SplitExistence.ChevalleyLieExistence
import Langlands.GroupScheme.SplitExistence.ToChevalleyData

/-! # Word images of pinned root vectors in a Chevalley model

For a split pinning `p` of a group `H` over a field `E`, integral `SL₂`-data `S` for the simple
roots of its based root datum, and a Chevalley model `Mc` of the Chevalley data built from `S`,
the negative maps of Kostant root maps with unit coefficients are the root maps of `Mc` at the
negative simple roots. Hence the pinned simple lifts have the integral Weyl matrices of `S`, and
the image of a pinned simple root vector under a word of simple lifts has the matrix
`n_w E_i n_w⁻¹`. Combined with the integral sign comparison of these matrices, this proves
`PinnedWordSignStatement`.
-/

noncomputable section

namespace Langlands.Endoscopy.Weighted.PinnedWordSign

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GroupScheme Nonstandard
open Langlands.GroupScheme.SplitExistence Langlands.Endoscopy.Weighted.Facet
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj GeometricLie Classical

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

section Group

variable {E : Type u} [Field E] {H : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom H.X.hom]
  {p : SplitPinning H}

open scoped MonoidalCategory

local notation "pt" => 𝟙_ (Over (Spec (CommRingCat.of E)))

/-- The negative maps of Kostant root maps with unit coefficients are the root maps of any
Chevalley model of the pinning at the negative simple roots. -/
theorem neg_eq_chevalley_one (m : KostantRootMaps p (fun _ => 1))
    {D : SplitExistence.ChevalleyData p.rootDatum p.base} (M : D.ChevGroup E)
    (a : p.base.support) (hE : ∃ y : E, y ≠ 0 ∧ 1 + y ≠ 0) :
    m.neg a = (p.chevalleyRootParametrization M (p.rootDatum.reflectionPerm a a)).hom := by
  have : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
  have : p.rootDatum.IsReduced := p.isReduced
  have : Module.Finite ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
  have : Module.Free ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1
  let jE := LocalSplitCell.baseScalar (R := E) pt
  have hα : p.rootDatum.root a ≠ 0 := (p.root_mem_relativeRoots a).1
  have hroot : p.rootDatum.root (p.rootDatum.reflectionPerm a a) = -p.rootDatum.root a := by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  have hur := (p.chevalleyRootParametrization M a.val).represents
  have hvr : (RelativeRoot.subgroup p.inclusion (-p.rootDatum.root a)).IsRepresentedBy
      (p.chevalleyRootParametrization M (p.rootDatum.reflectionPerm a a)).hom := by
    rw [← hroot]; exact (p.chevalleyRootParametrization M _).represents
  have hve : VectorGroup.IsTorusEquivariant p.inclusion
      (p.chevalleyRootParametrization M (p.rootDatum.reflectionPerm a a)).hom
      (-p.rootDatum.root a) := by
    rw [← hroot]; exact (p.chevalleyRootParametrization M _).torus_equivariant
  obtain ⟨l, hl⟩ := exists_eq_scaleHom_comp_of_factor (neg_ne_zero.mpr hα) hvr hve
    (m.neg_weight a)
  have hrel := m.relation a pt
  rw [KostantRootMaps.pos_eq_chevalley m M a, hl] at hrel
  obtain ⟨y, hy, hy1⟩ := hE
  have hl0 : l ≠ 0 := ne_zero_of_relationOver hα hur hrel hy hy1
  have hxr := isRepresentedBy_scaleHom_comp hvr hl0
  have hxe := m.neg_weight a
  rw [hl] at hxe
  have : IsAffineHom M.H.X.hom := M.affine
  have : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
  have : Smooth M.H.X.hom := M.smooth
  have : Mono M.t.hom.hom.left := (p.chevalleyPinning M).isMaximalTorus.2.1.mono
  obtain ⟨ε, hεv, hε⟩ : ∃ ε : ℤˣ, ε = -1 ∧
      RelativeRoot.IsOppositeFactorPair M.t (charOf E (p.rootDatum.root a))
        (M.rootPt a.val ((1 : Eˣ) : E))
        (M.rootPt (p.rootDatum.reflectionPerm a a) (((ε : ℤ) : E) * (((1 : Eˣ)⁻¹ : Eˣ) : E)),
          M.rootPt (p.rootDatum.reflectionPerm a a)
            (((ε : ℤ) : E) * (((1 : Eˣ)⁻¹ : Eˣ) : E))) := by
    refine ⟨-1, rfl, M.rootPt_mem_neg a.val _, M.rootPt_mem_neg a.val _, ?_⟩
    have e : ((((-1 : ℤˣ) : ℤ)) : E) * (((1 : Eˣ)⁻¹ : Eˣ) : E) = -(((1 : Eˣ)⁻¹ : Eˣ) : E) := by
      rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    rw [e, M.rootPt_opp_mul_rootPt_mul_rootPt_opp a 1]
    exact (normalizerPoints M.t).mul_mem
      (centralizerPoints_le_normalizerPoints M.t (M.torusPt_mem_centralizerPoints _))
      (M.weylPoint_mem_normalizerPoints a)
  have hpair := (Geometry.Building.DatumTransport.isOppositeFactorPair_transport_iff
    (p.chevalleyIso M).torusIso (p.chevalleyIso M).groupIso (p.chevalleyIso_square M)
    _ _ _).2 hε
  rw [p.chevalleyIso_root M a.val] at hpair
  have hpt (j : p.rootIndex) (s : E) :
      rationalPoints.map (p.chevalleyIso M).groupIso.hom (M.rootPt j s) =
        LocalSplitCell.rootPoint (p.chevalleyRootParametrization M j).hom pt (jE s) := by
    rw [← p.chevalleyRootCoordEquiv_apply, ← p.chevalleyRootParametrization_rationalPoint]
    rfl
  simp only [hpt, Units.val_one, inv_one, mul_one] at hpair
  have hz : LocalSplitCell.rootPoint
      (p.chevalleyRootParametrization M (p.rootDatum.reflectionPerm a a)).hom pt
        (jE ((ε : ℤ) : E)) =
      LocalSplitCell.rootPoint (LocalSplitCell.scaleHom l ≫
        (p.chevalleyRootParametrization M (p.rootDatum.reflectionPerm a a)).hom) pt
          (jE (((ε : ℤ) : E) / l)) := by
    rw [LocalSplitCell.rootPoint_scaleHom]
    congr 1
    change jE _ = jE l * jE _
    rw [← map_mul]
    congr 1
    field_simp
  rw [hz] at hpair
  have hx1 : LocalSplitCell.rootPoint (p.chevalleyRootParametrization M a.val).hom pt (jE 1)
      ≠ 1 := by
    intro h
    rw [← LocalSplitCell.rootPoint_zero (p.chevalleyRootParametrization M a.val).hom pt] at h
    have h' := SplitBigCell.rootPoint_injective hur pt h
    exact one_ne_zero (baseScalar_pt_injective (E := E) (h'.trans (map_zero jE).symm))
  have h := LocalSplitCell.one_add_mul_eq_zero_of_isOppositeFactorPair p.isSplitTorus hα hur
    hxr hxe hrel hx1 hpair
  have h' : jE (1 + 1 * (((ε : ℤ) : E) / l)) = jE 0 := by
    simpa only [map_add, map_mul, map_zero, map_one] using h
  have h'' := baseScalar_pt_injective (E := E) h'
  have hl' : l = (((-ε : ℤˣ) : ℤ) : E) := by
    rw [one_mul] at h''
    field_simp at h''
    push_cast
    linear_combination h''
  rw [hl, hl', hεv, neg_neg, Units.val_one, Int.cast_one, LocalSplitCell.scaleHom_one,
    Category.id_comp]

end Group

section Model

variable {E : Type u} [Field E] {H : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom H.X.hom]
  {p : SplitPinning H} [p.rootDatum.IsReduced] (S : SimpleRootData p.rootDatum p.base)
  (Mc : (S.toChevalleyLieData.toChevalleyData).ChevGroup E)

local instance : IsAffineHom Mc.H.X.hom := Mc.affine
local instance : IsAffine Mc.H.X.left := isAffine_of_isAffineHom Mc.H.X.hom
local instance : Smooth Mc.H.X.hom := Mc.smooth

theorem model_e (j : p.rootIndex) : (S.toChevalleyLieData.toChevalleyData).e j = S.rootOp j :=
  rfl

/-- The pinned simple lifts have the integral Weyl matrices `u_a(1) u_{-a}(-1) u_a(1)` of the
`SL₂`-data in the Chevalley model. -/
theorem modelMatrix_simpleLift_eq (m : KostantRootMaps p (fun _ => 1))
    (hE : ∃ y : E, y ≠ 0 ∧ 1 + y ≠ 0) (a : p.base.support) :
    (modelMatrix Mc (m.simpleLift a)).val = (S.weylMat a).map (Int.castRingHom E) := by
  have hpos : m.pos a = LocalSplitCell.scaleHom (((1 : ℤ)) : E) ≫
      (p.chevalleyRootParametrization Mc a.val).hom := by
    rw [Int.cast_one, LocalSplitCell.scaleHom_one, Category.id_comp]
    exact KostantRootMaps.pos_eq_chevalley m Mc a
  have hneg : m.neg a = LocalSplitCell.scaleHom (((1 : ℤ)) : E) ≫
      (p.chevalleyRootParametrization Mc (p.rootDatum.reflectionPerm a a)).hom := by
    rw [Int.cast_one, LocalSplitCell.scaleHom_one, Category.id_comp]
    exact neg_eq_chevalley_one m Mc a hE
  rw [KostantRootMaps.simpleLift, modelMatrix_mul, modelMatrix_mul, hpos, hneg,
    modelMatrix_simpleRootPoint, modelMatrix_simpleRootPoint, Units.val_mul, Units.val_mul]
  simp only [ChevalleyData.coe_x, model_e, SimpleRootData.rootOp_simple,
    SimpleRootData.rootOp_reflectionPerm_self, S.map_weylMat_eq, Int.cast_one, one_mul]

/-- A word of pinned simple lifts has the integral matrix `n_w` in the Chevalley model. -/
theorem modelMatrix_word (m : KostantRootMaps p (fun _ => 1))
    (hE : ∃ y : E, y ≠ 0 ∧ 1 + y ≠ 0) (w : List p.base.support) :
    (modelMatrix Mc (w.map m.simpleLift).prod).val = (S.wordMat w).map (Int.castRingHom E) := by
  induction w with
  | nil =>
    rw [List.map_nil, List.prod_nil, modelMatrix_one, Units.val_one, SimpleRootData.wordMat]
    exact (Matrix.map_one _ (map_zero _) (map_one _)).symm
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, modelMatrix_mul, Units.val_mul, ih,
      modelMatrix_simpleLift_eq S Mc m hE, SimpleRootData.wordMat]
    exact Matrix.map_mul.symm

/-- The inverse of a word of pinned simple lifts has the integral matrix `n_w⁻¹`. -/
theorem modelMatrix_word_inv (m : KostantRootMaps p (fun _ => 1))
    (hE : ∃ y : E, y ≠ 0 ∧ 1 + y ≠ 0) (w : List p.base.support) :
    (modelMatrix Mc (w.map m.simpleLift).prod)⁻¹.val =
      (S.wordMatInv w).map (Int.castRingHom E) := by
  have h : (S.wordMat w).map (Int.castRingHom E) * (S.wordMatInv w).map (Int.castRingHom E) =
      1 := by
    rw [← Matrix.map_mul, S.wordMat_mul_wordMatInv]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  apply Units.inv_eq_of_mul_eq_one_right
  rw [modelMatrix_word S Mc m hE]
  exact h

/-- The image of a pinned simple root vector under a word of pinned simple lifts has the
integral matrix `n_w E_i n_w⁻¹` in the Chevalley model. -/
theorem lieMat_word_rootVector (m : KostantRootMaps p (fun _ => 1))
    (hE : ∃ y : E, y ≠ 0 ∧ 1 + y ≠ 0) (w : List p.base.support) (i : p.base.support) :
    Mc.lieMat E (Lie.targetMapLinear (p.chevalleyIso Mc).groupIso.inv E
      (adjoint H E (w.map m.simpleLift).prod (p.pinning.rootVector i))) =
      (S.wordMat w * S.E i 1 * S.wordMatInv w).map (Int.castRingHom E) := by
  have hg' : GeneralLinear.affinePointsEquiv (Fin (S.toChevalleyLieData.toChevalleyData).n)
      (CommRingCat.of E) (CommAlgCat.of E E)
      (((w.map m.simpleLift).prod ≫ (p.chevalleyIso Mc).groupIso.inv.hom.hom) ≫
        Mc.i.hom.hom) = modelMatrix Mc (w.map m.simpleLift).prod := by
    unfold modelMatrix
    rw [Category.assoc, ← Grp.comp_hom_hom]
  have he : (S.toChevalleyLieData.toChevalleyData).eF (F := E) i.val =
      (S.E i 1).map (Int.castRingHom E) := by
    change ((S.rootOp i) 1).map (Int.castRingHom E) = _
    rw [SimpleRootData.rootOp_simple]
  rw [targetMapLinear_adjoint, ChevGroup.lieMat_adjoint, lieMat_rootVector, hg',
    modelMatrix_word S Mc m hE, modelMatrix_word_inv S Mc m hE, he]
  have h1 : (S.wordMat w * S.E i 1 * S.wordMatInv w).map (Int.castRingHom E) =
      (S.wordMat w).map (Int.castRingHom E) * (S.E i 1).map (Int.castRingHom E) *
        (S.wordMatInv w).map (Int.castRingHom E) := by
    rw [Matrix.map_mul, Matrix.map_mul]
  exact h1.symm

/-- The Lie algebra of `H` embeds into matrices through the Chevalley model. -/
theorem lieMat_targetMapLinear_injective :
    Function.Injective fun x : Additive (lieKernel H E) =>
      Mc.lieMat E (Lie.targetMapLinear (p.chevalleyIso Mc).groupIso.inv E x) := by
  intro x y h
  have h1 := Mc.lieMat_injective E h
  have h2 := congrArg (Lie.targetMapLinear (p.chevalleyIso Mc).groupIso.hom E) h1
  simp only [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, Iso.inv_hom_id] at h2
  have hid : ∀ z : Additive (lieKernel H E), Lie.targetMapLinear (𝟙 H) E z = z := fun z => by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact Category.comp_id _
  rwa [hid, hid] at h2

end Model

/-- Words of simple roots act on the characters through the Weyl group elements of the
words. -/
theorem simpleWord_smul {E : Type u} [Field E] {H : GroupScheme (Spec (CommRingCat.of E))}
    [IsAffineHom H.X.hom] (p : SplitPinning H) (L : List p.base.support)
    (χ : characterLattice p.torus) :
    simpleWord p L • χ = weylWord p.rootDatum p.base L χ := by
  induction L with
  | nil => simp [simpleWord]
  | cons a L ih =>
    rw [weylWord_cons, ← ih, show simpleWord p (a :: L) =
      RootPairing.weylGroup.ofIdx p.rootDatum a * simpleWord p L by simp [simpleWord],
      mul_smul, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul]

/-- Casting an integral matrix to a commutative ring commutes with integer scaling. -/
theorem map_int_zsmul {R : Type*} [CommRing R] {n : Type*} (z : ℤ) (A : Matrix n n ℤ) :
    (z • A).map (Int.castRingHom R) = z • A.map (Int.castRingHom R) := by
  ext c d
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, zsmul_eq_mul, map_mul,
    eq_intCast]

/-- **The sign comparison of word images of pinned root vectors.** -/
theorem pinnedWordSign : PinnedWordSignStatement.{u,v} := by
  intro K _ M _ p m K' _ M' _ p' m' b hE hE' hC w w' i j h
  have : Module.Finite ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
  have : Module.Finite ℤ (characterLattice p'.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p'.isSplitTorus).2
  have : p.rootDatum.IsReduced := p.isReduced
  have : p'.rootDatum.IsReduced := p'.isReduced
  obtain ⟨S⟩ := nonempty_simpleRootData p.rootDatum p.base
  obtain ⟨S'⟩ := nonempty_simpleRootData p'.rootDatum p'.base
  obtain ⟨Mc⟩ := (S.toChevalleyLieData.toChevalleyData).nonempty_chevGroup K
  obtain ⟨Mc'⟩ := (S'.toChevalleyLieData.toChevalleyData).nonempty_chevGroup K'
  rw [simpleWord_smul, simpleWord_smul] at h
  obtain ⟨z, hz, hz'⟩ := exists_sign S S' b hC w w' i j h
  refine ⟨z, ?_, ?_⟩
  · apply lieMat_targetMapLinear_injective S Mc
    simp only [map_zsmul, lieMat_word_rootVector S Mc m hE, hz, map_int_zsmul]
  · apply lieMat_targetMapLinear_injective S' Mc'
    simp only [map_zsmul, lieMat_word_rootVector S' Mc' m' hE', hz', map_int_zsmul]

end Langlands.Endoscopy.Weighted.PinnedWordSign
