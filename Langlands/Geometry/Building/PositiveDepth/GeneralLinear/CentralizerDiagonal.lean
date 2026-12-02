import Langlands.Geometry.Building.PositiveDepth.GeneralLinear.DiagonalDepth
import Langlands.Geometry.Building.PositiveDepth.SplitTorusCoordinates
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerTorus
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.LocalField.UnitFiltrationIndex

/-!
# `Z(F)_r` for `GL_N` with the diagonal torus

For parahoric-building data of `GL_N` whose maximal split torus is the diagonal torus, the
centralizer `Z` of the torus is isomorphic to the diagonal split torus `D = 𝔾_m^N` compatibly
with the inclusions into `GL_N` (`isRepresentedBy_torusCentralizer_diagTorus`). Hence `Z` is a
torus, `Z(F)_r` is the minimal congruent subgroup of the torus `Z` over `F`
(`minimalCongruentCentralizerPoints_eq_basePoints`), and an isomorphism of tori carries minimal
congruent subgroups over `F` onto each other (`map_minimalCongruentBasePoints_iso`, from
`minimalCongruentPoints_map_iso` over the maximal unramified extension and the naturality of
scalar extension `rationalExtend_map`). So a coordinate description of `D(F)_r` gives the
description of the image of `Z(F)_r` in `GL_N(F)` required by
`map_positiveDepthGroup_eq_depthGroup` (`centralizerDepthDiagonal`). The coordinate formula at
positive depth is `mem_minimalCongruentBasePoints_splitTorus_iff`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison Langlands.FML
open Langlands.LocalGalois.Separable
open Langlands.Geometry.Building.GeneralLinearParahoric

namespace Langlands.Geometry.Building.GeneralLinearPositiveDepth

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- An isomorphism of commutative group schemes `e : S ≅ T` over `F` whose base changes to the
maximal unramified extension are tori carries `S(F)_r` onto `T(F)_r`. -/
theorem map_minimalCongruentBasePoints_iso (S T : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine (torusUnramifiedBaseChange F S).X.left]
    [IsAffine (torusUnramifiedBaseChange F T).X.left]
    (hS : IsTorus (torusUnramifiedBaseChange F S).toGrp)
    (hT : IsTorus (torusUnramifiedBaseChange F T).toGrp) (e : S.toGrp ≅ T.toGrp) (r : ℝ≥0) :
    (minimalCongruentBasePoints F S hS r).map (rationalPoints.map e.hom) =
      minimalCongruentBasePoints F T hT r := by
  let eK : (torusUnramifiedBaseChange F S).toGrp ≅ (torusUnramifiedBaseChange F T).toGrp :=
    (GroupScheme.baseChange (baseMap F (inertiaFixedField F))).mapIso e
  have hK := minimalCongruentPoints_map_iso F _ _ hS hT eK r
  have hnat : ∀ t, rationalExtend F (inertiaFixedField F) T.toGrp (rationalPoints.map e.hom t) =
      rationalPoints.map eK.hom (rationalExtend F (inertiaFixedField F) S.toGrp t) :=
    fun t => rationalExtend_map F (inertiaFixedField F) e.hom t
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    change rationalExtend F (inertiaFixedField F) T.toGrp (rationalPoints.map e.hom t) ∈
      minimalCongruentPoints F (torusUnramifiedBaseChange F T) hT r
    rw [hnat, ← hK]
    exact ⟨_, ht, rfl⟩
  · intro hz
    refine ⟨(DatumTransport.pointsEquiv e).symm z, ?_, ?_⟩
    · change rationalExtend F (inertiaFixedField F) S.toGrp
        ((DatumTransport.pointsEquiv e).symm z) ∈
          minimalCongruentPoints F (torusUnramifiedBaseChange F S) hS r
      have hz' : rationalExtend F (inertiaFixedField F) T.toGrp z ∈
          (minimalCongruentPoints F _ hS r).map (rationalPoints.map eK.hom) := by
        rw [hK]
        exact hz
      obtain ⟨s, hs, hseq⟩ := hz'
      have hzz : z = rationalPoints.map e.hom ((DatumTransport.pointsEquiv e).symm z) := by
        rw [← DatumTransport.pointsEquiv_apply, MulEquiv.apply_symm_apply]
      rw [hzz, hnat] at hseq
      have hinj : Function.Injective (rationalPoints.map eK.hom) :=
        (DatumTransport.pointsEquiv eK).injective
      rw [← hinj hseq]
      exact hs
    · change rationalPoints.map e.hom ((DatumTransport.pointsEquiv e).symm z) = z
      rw [← DatumTransport.pointsEquiv_apply, MulEquiv.apply_symm_apply]

variable {N : ℕ}

/-- For `n ≥ 1`, `u ∈ U^n` exactly when `ord (u - 1) ≥ n`. -/
private theorem mem_unitFiltration_iff_coordLattice {n : ℕ} (hn : 0 < n) (u : Fˣ) :
    u ∈ unitFiltration F n ↔ (u : F) - 1 ∈ coordLattice F n :=
  (mem_unitFiltration_iff_of_pos F hn u).trans mem_coordLattice.symm

section Diagonal

variable (P : ParahoricBuildingData (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
  (σ : P.S ≅ diagonalSplitTorus F N)
  (f : GeneralLinear.groupScheme (Fin N) (CommRingCat.of F) ≅
    GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))
  (h : P.i ≫ f.hom = CommGroupScheme.groupHom σ.hom ≫ diagTorus F N)

/-- The centralizer of the transported data is a torus: it is isomorphic to the diagonal split
torus. -/
theorem isTorus_centralizer_basedTransport : IsTorus (P.basedTransport σ f h).centralizer.Z :=
  IsTorus.of_iso (SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy
    isRepresentedBy_torusCentralizer_diagTorus
      (P.basedTransport σ f h).centralizer.isRepresentedBy).symm
    (IsSplitTorus.isTorus (isSplitTorus_splitTorus (ULift.{u} (Fin N))))

/-- **`Z(F)_r` in matrix form.** For `r > 0`, the image of `Z(F)_r` in `GL_N(F)` consists of
the diagonal matrices with entries in `1 + 𝔪^⌈r⌉`. -/
theorem centralizerDepthDiagonal {r : ℝ≥0} (hr : 0 < (r : ℝ)) :
    CentralizerDepthDiagonal P σ f h r := by
  let P' := P.basedTransport σ f h
  let e := SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy
    isRepresentedBy_torusCentralizer_diagTorus P'.centralizer.isRepresentedBy
  have he : e.hom ≫ P'.centralizer.j = diagTorus F N :=
    SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp _ _
  have hD0 : IsTorus (diagonalSplitTorus F N).toGrp :=
    IsSplitTorus.isTorus (isSplitTorus_splitTorus (ULift.{u} (Fin N)))
  have hT : IsTorus P'.centralizer.Z := IsTorus.of_iso e.symm hD0
  have hD := mem_minimalCongruentBasePoints_splitTorus_iff F (ULift.{u} (Fin N))
    (IsTorus.baseChange hD0) (NNReal.coe_pos.mp hr)
  have hceil : 0 < ⌈(r : ℝ)⌉₊ := Nat.ceil_pos.mpr hr
  have hceilz : ((⌈(r : ℝ)⌉₊ : ℕ) : ℤ) = ⌈(r : ℝ)⌉ := by
    rw [Int.natCast_ceil_eq_ceil hr.le]
  have hZr : P'.minimalCongruentCentralizerPoints r =
      (minimalCongruentBasePoints F (diagonalSplitTorus F N) (IsTorus.baseChange hD0) r).map
        (rationalPoints.map e.hom) := by
    rw [P'.minimalCongruentCentralizerPoints_eq_basePoints hT r]
    exact (map_minimalCongruentBasePoints_iso (diagonalSplitTorus F N)
      (P'.centralizerCommGroup hT) (IsTorus.baseChange hD0) (IsTorus.baseChange hT) e r).symm
  intro g
  change g ∈ (P'.minimalCongruentCentralizerPoints r).map
    (rationalPoints.map P'.centralizer.j) ↔ _
  rw [hZr]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨fun a => splitTorus.affinePointsEquiv (ULift.{u} (Fin N))
      (𝟙 (Spec (CommRingCat.of F))) t ⟨a⟩, fun a => ?_, ?_⟩
    · rw [← hceilz]
      exact (mem_unitFiltration_iff_coordLattice hceil _).1 ((hD t).1 ht ⟨a⟩)
    · apply toMatrixGL.injective
      rw [MulEquiv.apply_symm_apply, ← toMatrixGL_map_diagTorus, ← he]
      change toMatrixGL (rationalPoints.map P'.centralizer.j (rationalPoints.map e.hom t)) =
        toMatrixGL (rationalPoints.map (e.hom ≫ P'.centralizer.j) t)
      rw [DatumTransport.map_comp_apply]
  · rintro ⟨d, hd, rfl⟩
    refine ⟨rationalPoints.map e.hom (torusPoint d), ⟨torusPoint d, (hD _).2 fun a => ?_, rfl⟩,
      ?_⟩
    · have hda : splitTorus.affinePointsEquiv (ULift.{u} (Fin N)) (𝟙 (Spec (CommRingCat.of F)))
          (torusPoint d) a = d a.down := by
        simp [torusPoint]
      rw [hda, mem_unitFiltration_iff_coordLattice hceil, hceilz]
      exact hd a.down
    · apply toMatrixGL.injective
      rw [MulEquiv.apply_symm_apply, ← toMatrixGL_map_torusPoint, ← he]
      change toMatrixGL (rationalPoints.map P'.centralizer.j
          (rationalPoints.map e.hom (torusPoint d))) =
        toMatrixGL (rationalPoints.map (e.hom ≫ P'.centralizer.j) (torusPoint d))
      rw [DatumTransport.map_comp_apply]

end Diagonal

end Langlands.Geometry.Building.GeneralLinearPositiveDepth
