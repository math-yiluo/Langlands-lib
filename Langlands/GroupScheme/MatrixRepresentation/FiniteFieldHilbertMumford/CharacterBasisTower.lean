import Langlands.AbelianScheme.NeronModelBaseChangeSpecialization
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.TorusOrder
import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Langlands.GroupScheme.MatrixRepresentation.GaloisCharacterSpaces
import Langlands.AbelianScheme.Tate.BaseChangeCoherence

/-! # Extending a character basis of a torus through a field tower -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Module
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.GroupScheme.MatrixRepresentation

open StarActionFiniteStage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

section PointEntries

variable {R : CommRingCat.{u}} {G : GroupScheme (Spec R)} {n : Type} [Fintype n] [DecidableEq n]

/-- Each entry of a point matrix is a pulled-back coordinate function, so it
depends only on the underlying scheme morphism of the point. -/
theorem pointMatrix_apply_eq_appTop (ρ : MatrixRepresentation G n) (T : Over (Spec R))
    (x : T ⟶ G.X) (r s : n) :
    (ρ.pointMatrix T x : Matrix n n Γ(T.left, ⊤)) r s =
      (x.left ≫ ρ.hom.hom.left).appTop (GeneralLinear.entrySection n R r s) := by
  rw [pointMatrix_apply, GeneralLinear.pointsEquiv_apply_apply]
  rfl

end PointEntries

section Basis

variable {L K : Type u} [Field L] [Field K] [Algebra L K] {n : Type} [Fintype n] [DecidableEq n]

/-- The basis of `n → K` whose vectors are the images of the vectors of a
basis of `n → L`. -/
def basisExtend (b : Basis n L (n → L)) : Basis n K (n → K) :=
  (Pi.basisFun K n).map (Matrix.GeneralLinearGroup.toLin
    (Matrix.GeneralLinearGroup.map (algebraMap L K) (basisCoordinateGL b)⁻¹)).toLinearEquiv

theorem basisExtend_apply (b : Basis n L (n → L)) (j : n) :
    basisExtend (K := K) b j = fun r => algebraMap L K (b j r) := by
  funext r
  rw [basisExtend, Basis.map_apply, Pi.basisFun_apply]
  change ((Matrix.GeneralLinearGroup.map (algebraMap L K) (basisCoordinateGL b)⁻¹ :
      Matrix n n K) *ᵥ Pi.single j 1) r = _
  rw [Matrix.mulVec_single_one]
  change algebraMap L K (((Pi.basisFun L n).toMatrix b) r j) = _
  rw [Basis.toMatrix_apply, Pi.basisFun_repr]

theorem basisCoordinateGL_basisExtend (b : Basis n L (n → L)) :
    basisCoordinateGL (basisExtend (K := K) b) =
      Matrix.GeneralLinearGroup.map (algebraMap L K) (basisCoordinateGL b) := by
  rw [← inv_inj, ← map_inv]
  apply Units.ext
  ext r s
  change ((Pi.basisFun K n).toMatrix (basisExtend b)) r s =
    algebraMap L K (((Pi.basisFun L n).toMatrix b) r s)
  rw [Basis.toMatrix_apply, Basis.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_repr,
    basisExtend_apply]

end Basis

section Tower

variable {k L K : Type u} [Field k] [Field L] [Field K] [Algebra k L] [Algebra k K]
  [Algebra L K] [IsScalarTower k L K]
  {G : GroupScheme (Spec (CommRingCat.of k))} {n : Type} [Fintype n] [DecidableEq n]

local notation "bL" => algebraBaseMap k L
local notation "j" => algebraBaseMap L K

/-- The scalar map of a test scheme over `K`, viewed over `L`, is the scalar
map over `K` after the field map. -/
theorem scalarMap_algebraBaseMap (U : Over (Spec (CommRingCat.of K))) (a : L) :
    scalarMap ((Over.map j).obj U) a = scalarMap U (algebraMap L K a) := by
  change ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫
      (U.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L K))).appTop).hom a =
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ U.hom.appTop).hom (algebraMap L K a)
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

variable (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
  (ρ : MatrixRepresentation G n)

omit [Algebra k K] [IsScalarTower k L K] in
/-- A character vector of the restriction to `T_L` stays a character vector of
the restriction to `T_K`, for the character extended through the tower. -/
theorem mem_characterSpace_baseChange_tower
    [IsAffineHom ((GroupScheme.baseChange bL).obj T.toGrp).X.hom]
    (c : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) (hc : j ≫ bL = c)
    [IsAffineHom ((GroupScheme.baseChange c).obj T.toGrp).X.hom]
    (θ : rationalCharacters ((CommGroupScheme.baseChange bL).obj T).toGrp) {w : n → L}
    (hw : w ∈ ((ρ.baseChange bL).restrict ((GroupScheme.baseChange bL).map i)).characterSpace θ) :
    (fun r => algebraMap L K (w r)) ∈
      ((ρ.baseChange c).restrict ((GroupScheme.baseChange c).map i)).characterSpace
        ((rationalCharacters.equivCharacterLattice _).symm
          (towerCharacterOf bL j T c hc (rationalCharacters.equivCharacterLattice _ θ))) := by
  subst hc
  apply (mem_characterSpace_iff_points _ _ _).mpr
  intro U x
  let z : U ⟶ ((GroupScheme.baseChange j).obj
      ((GroupScheme.baseChange bL).obj T.toGrp)).X :=
    x ≫ (baseChangeCompIso bL j T.toGrp).hom.hom.hom
  let x' := baseChangePointsEquiv j ((GroupScheme.baseChange bL).obj T.toGrp) U z
  have h := characterSpace_pointMatrix hw ((Over.map j).obj U) x'
  have hm : (((ρ.baseChange (j ≫ bL)).restrict
      ((GroupScheme.baseChange (j ≫ bL)).map i)).pointMatrix U x : Matrix n n Γ(U.left, ⊤)) =
      (((ρ.baseChange bL).restrict ((GroupScheme.baseChange bL).map i)).pointMatrix
        ((Over.map j).obj U) x' : Matrix n n Γ(((Over.map j).obj U).left, ⊤)) := by
    have hl : (baseChangePointsEquiv (j ≫ bL) G U
          (x ≫ ((GroupScheme.baseChange (j ≫ bL)).map i).hom.hom)).left =
        (baseChangePointsEquiv bL G ((Over.map j).obj U)
          (x' ≫ ((GroupScheme.baseChange bL).map i).hom.hom)).left := by
      change (x.left ≫ ((Over.pullback (j ≫ bL)).map i.hom.hom).left) ≫
          pullback.fst G.X.hom (j ≫ bL) =
        ((x.left ≫ (baseChangeCompIso bL j T.toGrp).hom.hom.hom.left ≫
          pullback.fst _ j) ≫ ((Over.pullback bL).map i.hom.hom).left) ≫
          pullback.fst G.X.hom bL
      simp only [Over.pullback_map_left, Category.assoc, pullback.lift_fst]
      rw [← Langlands.AbelianScheme.NeronBaseChange.baseChangeCompIso_hom_fst_fst bL j T.toGrp]
      simp only [Category.assoc]
      rfl
    rw [pointMatrix_restrict, pointMatrix_restrict, pointMatrix_baseChange,
      pointMatrix_baseChange]
    ext r s
    rw [pointMatrix_apply_eq_appTop, pointMatrix_apply_eq_appTop, hl]
    rfl
  have he : (characterEval (G := (GroupScheme.baseChange (j ≫ bL)).obj T.toGrp)
      ((rationalCharacters.equivCharacterLattice _).symm
      (towerCharacterOf bL j T (j ≫ bL) rfl
        (rationalCharacters.equivCharacterLattice _ θ))) U x : Γ(U.left, ⊤)) =
      (characterEval θ ((Over.map j).obj U) x' : Γ(((Over.map j).obj U).left, ⊤)) := by
    rw [characterEval_apply, characterEval_apply]
    exact congrArg Units.val
      (characterLattice_baseChange_points j ((CommGroupScheme.baseChange bL).obj T)
        (rationalCharacters.equivCharacterLattice _ θ) U z)
  have hs : (fun r => scalarMap U (algebraMap L K (w r))) =
      fun r => scalarMap ((Over.map j).obj U) (w r) :=
    funext fun r => (scalarMap_algebraBaseMap U (w r)).symm
  rw [hs, hm, he]
  exact h

/-- For a basis of character vectors of the restriction to `T_L`, the Laurent
order bound over `K` of a cocharacter of `T_L`, extended to `T_K`, is the lower
bound on the weights of the nonzero coordinates in the extended basis. -/
theorem cocharacterOrbitVector_order_iff_tower [IsAffineHom T.toGrp.X.hom]
    (b : Basis n L (n → L))
    (θ : n → rationalCharacters ((CommGroupScheme.baseChange bL).obj T).toGrp)
    (hθ : ∀ a, b a ∈ ((ρ.baseChange bL).restrict
      ((GroupScheme.baseChange bL).map i)).characterSpace (θ a))
    (ν : cocharacterLattice ((CommGroupScheme.baseChange bL).obj T)) (u : n → K) (m : ℤ) :
    (∀ a d, d < m →
        ((ρ.baseChange (algebraBaseMap k K)).cocharacterOrbitVector
          (CommGroupScheme.groupHom (cocharacterLattice.towerExtension k L K T ν) ≫
            (GroupScheme.baseChange (algebraBaseMap k K)).map i) u a).coeff d = 0) ↔
      ∀ a, ((Matrix.GeneralLinearGroup.map (algebraMap L K) (basisCoordinateGL b) :
          Matrix n n K) *ᵥ u) a ≠ 0 →
        m ≤ latticePairing ((CommGroupScheme.baseChange bL).obj T)
          (rationalCharacters.equivCharacterLattice _ (θ a)) ν := by
  have : IsAffineHom ((GroupScheme.baseChange bL).obj T.toGrp).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd T.toGrp.X.hom _))
  have : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj T.toGrp).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd T.toGrp.X.hom _))
  have : IsAffineHom ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd T.toGrp.X.hom _))
  rw [cocharacterOrbitVector_order_iff_of_characterBasis _ _ (basisExtend b)
    (fun a => (rationalCharacters.equivCharacterLattice _).symm
      (towerCharacterOf bL j T _ Lie.algebraBaseMap_tower
        (rationalCharacters.equivCharacterLattice _ (θ a))))
    (fun a => by
      rw [basisExtend_apply]
      exact mem_characterSpace_baseChange_tower T i ρ _ _ _ (hθ a))]
  simp only [basisCoordinateGL_basisExtend, AddEquiv.apply_symm_apply,
    cocharacterLattice.pairing_towerExtension]

end Tower

end Langlands.GroupScheme.MatrixRepresentation
