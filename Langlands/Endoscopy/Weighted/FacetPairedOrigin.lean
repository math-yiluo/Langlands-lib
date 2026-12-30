import Langlands.Endoscopy.Weighted.FacetPairedWord
import Langlands.Endoscopy.Weighted.FacetOriginModelExistenceProof
import Langlands.Endoscopy.Weighted.FacetOriginLiftsProof

/-! # Integral sections in pinned matrix coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable IsLocalRing Matrix
open scoped CategoryTheory.MonObj GeometricLie RationalLie Langlands.GroupScheme.Lie.FieldLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

open private lift_point from Langlands.Endoscopy.Weighted.FacetOriginLiftsProof

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "κ" => ResidueField O
local notation "Ω" => AlgebraicClosure k

attribute [local instance] originAffineExtension

local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "extS" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k Ω)) G

namespace OriginMatrices

variable {C : Chart R P} {S : SplitChart R k}

/-- A common invertible matrix gives a section with the two prescribed points. -/
def LiftsPoints (T : OriginMatrices C S) (U : C.OriginModel S) : Prop :=
  ∀ (x : Lie.AffinePoints (extG C.G) K) (z : Lie.AffinePoints (extS S.G) Ω)
    (m : GeneralLinearGroup (Fin T.n) O),
    modelMatrix (p := C.originPin) T.generic x = GeneralLinearGroup.map (algebraMap O K) m →
    modelMatrix (p := C.residuePin S) T.special z = GeneralLinearGroup.map B.integerResidue m →
    ∃ d, U.genericSection d = C.pinningToChart x ∧
      U.reduce d = Lie.affineBaseChangeEquiv k Ω S.G Ω z

namespace ResidueComparison

variable {T : OriginMatrices C S}
  {M : T.Realization} (U : T.ResidueComparison M)

private local instance : IsAffineHom M.N.X.hom := M.red.isAffineHom

private theorem paired_point_lift (x : Lie.AffinePoints (extG C.G) K)
    (z : Lie.AffinePoints (extS S.G) Ω) (m : GeneralLinearGroup (Fin T.n) O)
    (hK : modelMatrix (p := C.originPin) T.generic x = GeneralLinearGroup.map (algebraMap O K) m)
    (hκ : modelMatrix (p := C.residuePin S) T.special z = GeneralLinearGroup.map B.integerResidue m) :
    ∃ s : (T.model M).integralSections,
      (T.model M).integralPointMap s = sectionsEquiv C.G (C.pinningToChart x) ∧
      U.points (Lie.affineMap M.N (Algebra.ofId O κ) (AffineWeil.sectionsCoeffEquiv O M.N s)) =
        Lie.affineBaseChangeEquiv k Ω S.G Ω z := by
  obtain ⟨y, hy⟩ := U.points.surjective (Lie.affineBaseChangeEquiv k Ω S.G Ω z)
  have hmy : M.rep.affineMatrix (CommAlgCat.of O κ) y = GeneralLinearGroup.map (residue O) m := by
    have he : GeneralLinearGroup.map B.extensionIntegersResidue.toRingHom
        (M.rep.affineMatrix (CommAlgCat.of O κ) y) = GeneralLinearGroup.map B.integerResidue m := by
      rw [← U.points_matrix, hy, residueMatrix, MulEquiv.symm_apply_apply]
      exact hκ
    apply Units.ext
    ext a b
    apply B.extensionIntegersResidue.injective
    exact congrArg (fun g => g.val a b) he
  let : IsImmersion M.rep.hom.hom.left := M.immersion
  let : IsLocalHom (Algebra.ofId O κ).toRingHom := inferInstanceAs (IsLocalHom (residue O))
  obtain ⟨t, ht, ht'⟩ := lift_point M.rep (Algebra.ofId O K) Subtype.val_injective
    (Algebra.ofId O κ) m (T.genericPoint M x) y ((T.genericPoint_matrix M x).trans hK) hmy
  let e := AffineWeil.sectionsCoeffEquiv O M.N
  refine ⟨e.symm t, T.integralPointMap_eq M _ x ?_, ?_⟩
  · rw [e.apply_symm_apply]
    exact ht
  · rw [e.apply_symm_apply, ht', hy]

end ResidueComparison

open private ResidueComparison.tangent_lift from Langlands.Endoscopy.Weighted.FacetOriginLiftsProof

variable (T : OriginMatrices C S) (M : T.Realization)

private local instance : IsAffineHom M.N.X.hom := M.red.isAffineHom
private local instance : IsAffineHom T.generic.H.X.hom := T.generic.affine

/-- Diagonal entries of the generic matrix of a section are integral. -/
private theorem integral_weight (t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (d : (T.model M).integralSections)
    (hd : (T.model M).integralPointMap d = sectionsEquiv C.G (C.point t)) (a : Fin T.n) :
    (Lie.characterValue (T.common.left.wt a) t : K) ∈ O := by
  let u := AffineWeil.sectionsCoeffEquiv O M.N d
  obtain ⟨y, hy⟩ := (M.points K T.generic).surjective (Lie.affineMap M.N (Algebra.ofId O K) u)
  obtain ⟨x, hx⟩ := (Lie.postIso T.pinnedIso K).symm.surjective y
  have e : Lie.affineMap M.N (Algebra.ofId O K) u = T.genericPoint M x := by
    rw [genericPoint, hx, hy]
  have ex : x = t ≫ C.originPin.inclusion.hom.hom := by
    apply C.pinningToChart.injective
    exact (sectionsEquiv C.G).injective ((T.integralPointMap_eq M d x e).symm.trans hd)
  subst x
  have hm := T.genericPoint_matrix M (t ≫ C.originPin.inclusion.hom.hom)
  rw [← e] at hm
  have he := M.rep.affineMatrix_naturality (CommAlgCat.ofHom (Algebra.ofId O K)) u
  have h := congrArg (fun g => g.val a a) (hm.symm.trans he)
  change (modelMatrix (p := C.originPin) T.generic (t ≫ C.originPin.inclusion.hom.hom)).val a a =
    (algebraMap O K) ((M.rep.affineMatrix (CommAlgCat.of O O) u).val a a) at h
  rw [modelMatrix_torus, Matrix.diagonal_apply_eq] at h
  rw [h]
  exact ((M.rep.affineMatrix (CommAlgCat.of O O) u).val a a).property

/-- The diagonal weights generate the full lattice. Using the inverse section
as well supplies integral values for the negatives of the generators. -/
private theorem integral_character (t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (d : (T.model M).integralSections)
    (hd : (T.model M).integralPointMap d = sectionsEquiv C.G (C.point t))
    (χ : characterLattice C.p.toSplitPinning.torus) : (Lie.characterValue χ t : K) ∈ O := by
  have hi : (T.model M).integralPointMap d⁻¹ = sectionsEquiv C.G (C.point t⁻¹) := by
    have he : C.point t⁻¹ = (C.point t)⁻¹ := by
      unfold Chart.point
      rw [GrpObj.inv_comp, map_inv]
      group
    rw [map_inv, hd, he, map_inv]
  let V : AddSubgroup (characterLattice C.p.toSplitPinning.torus) :=
    { carrier := {ψ | (Lie.characterValue ψ t : K) ∈ O ∧ (Lie.characterValue ψ t⁻¹ : K) ∈ O}
      zero_mem' := by simp [Lie.characterValue_zero]
      add_mem' := by
        rintro ψ φ ⟨hψ, hψ'⟩ ⟨hφ, hφ'⟩
        have he (b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
            Lie.characterValue (ψ + φ) b = Lie.characterValue ψ b * Lie.characterValue φ b := by
          unfold Lie.characterValue
          rw [comp_groupHom_add, map_mul]
        exact ⟨by rw [he]; exact mul_mem hψ hφ, by rw [he]; exact mul_mem hψ' hφ'⟩
      neg_mem' := by
        rintro ψ ⟨hψ, hψ'⟩
        have he (b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
            Lie.characterValue (-ψ) b = Lie.characterValue ψ b⁻¹ := by
          have hn : b ≫ (CommGroupScheme.groupHom (-ψ)).hom.hom =
              (b ≫ (CommGroupScheme.groupHom ψ).hom.hom)⁻¹ :=
            congrArg Additive.toMul ((evalPoint b).map_neg _)
          rw [Lie.characterValue, Lie.characterValue, hn, GrpObj.inv_comp]
        exact ⟨by rw [he]; exact hψ', by rw [he, inv_inv]; exact hψ⟩ }
  have hle : AddSubgroup.closure (Set.range T.common.left.wt) ≤ V := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨T.integral_weight M t d hd a, T.integral_weight M _ _ hi a⟩
  rw [T.common.left.closure_range_wt] at hle
  have hχ : χ ∈ V := hle (AddSubgroup.mem_top χ)
  exact hχ.1

variable {W : Set D.I} {w : Words W} {N : ℕ}

theorem common_root (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy w) (hS : S.NormalizedBy w) (a : R) :
    CommonMatrix B (T.X (C.root a)) (T.Z (S.root a)) := by
  refine rootMatrixPropagation hp hr hC hS T.X T.Z T.Z_injective T.X_lie T.Z_lie
    ?_ ?_ (fun _ b _ => T.rootLine b) a
  · intro b
    obtain ⟨m, hm, hm'⟩ := T.coroot b
    exact ⟨m, hm.symm, hm'.symm⟩
  · intro j
    obtain ⟨m, hm, hm'⟩ := T.simple j
    exact ⟨m, hm.symm, hm'.symm⟩

/-- Use the same pinned matrices for tangent compatibility, lifting of points,
and recovery of all torus coordinates. -/
theorem exists_paired_origin (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy w) (hS : S.NormalizedBy w) :
    ∃ U : C.OriginModel S, U.ReadsTorus ∧ T.LiftsPoints U := by
  obtain ⟨M, hM⟩ := T.exists_descended
  obtain ⟨U⟩ := T.nonempty_residueComparison M LeviCoordinates.chevalleyFieldComparison
  let A : C.OriginLifts S :=
    { model := T.model M
      descent := hM
      points := U.points
      tangent := U.tangent
      scalar := U.scalar
      equivariant := U.equivariant
      torus := by
        intro f h0 hadd
        obtain ⟨m, t, t', ht, ht', e, e'⟩ := originTorusMatrices T f h0 hadd
        obtain ⟨d, hd, hd'⟩ := U.paired_point_lift _ _ m e e'
        exact ⟨d, t, t', hd, ht, hd', ht'⟩
      toral := by
        intro v
        obtain ⟨m, hm, hm'⟩ := T.toral v
        exact ResidueComparison.tangent_lift U _ _ ⟨m, hm.symm, hm'.symm⟩
      root := fun a => ResidueComparison.tangent_lift U _ _ (T.common_root hp hr hC hS a) }
  refine ⟨A.originModel separableLatticeStabilizer, ?_, ?_⟩
  · intro t d hd χ
    exact T.integral_character M t d ((MulEquiv.symm_apply_eq (sectionsEquiv C.G)).mp hd) _
  · intro x z m hK hκ
    obtain ⟨d, hd, hd'⟩ := U.paired_point_lift x z m hK hκ
    exact ⟨d, (MulEquiv.symm_apply_eq (sectionsEquiv C.G)).mpr hd,
      (A.special_reduction d).trans hd'⟩

end OriginMatrices
end Langlands.Endoscopy.Weighted.Facet
