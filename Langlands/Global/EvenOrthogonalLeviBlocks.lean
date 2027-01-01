import Langlands.Global.SplitBCLeviBlocks
import Langlands.Global.EvenOrthogonalSameLeviIntertwining
import Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenLeviFactors

/-!
# The adelic block embedding for even special orthogonal groups

Use the block matrix of the widened cuts, with the residual space reindexed
by `resCoord`. The matrix preserves the form of discriminant `d` precisely
when the residual block preserves the smaller form. The two outer blocks
contribute reciprocal determinants.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open scoped Matrix CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.EvenOrthogonalGroupScheme

open _root_.Langlands.Endoscopy _root_.Langlands.Endoscopy.SplitBC
open _root_.Langlands.Endoscopy.EvenOrthogonal.MatrixModel
  (Coord gramCoeff gramUnit mid mid' val_mid val_mid' pairPerm points)
open _root_.Langlands.Endoscopy.GenericIntertwining.ClassicalForm
  (resCoord resEquiv resEquiv_apply evenPerm_cellPos evenSwap)
open _root_.Langlands.Global _root_.Langlands.GroupScheme

section Field

variable {m : ℕ} (c : EvenOrthogonal.Cuts m) {F : Type*} [Field F] [NeZero (2 : F)] (d : Fˣ)

private theorem coeff_outside (i : Coord m) (h : (i : ℕ) < m ∨ m + 1 < (i : ℕ)) :
    gramCoeff m d i = 1 := by
  have hn : i ≠ mid m := fun e => by subst i; rw [val_mid] at h; omega
  have hn' : i ≠ mid' m := fun e => by subst i; rw [val_mid'] at h; omega
  simp [gramCoeff, hn, hn']

private theorem coeff_left (s : LeviBlocks.Cell c.widen) :
    gramCoeff m d (LeviBlocks.cellPos c.widen (.inl s)) = 1 := by
  apply coeff_outside
  left
  exact lt_of_lt_of_le (LeviBlocks.blockPos_lt_last (b := .sp) c.widen s.1 s.2)
    (SplitBC.last_le c)

private theorem coeff_right (s : LeviBlocks.Cell c.widen) :
    gramCoeff m d (LeviBlocks.cellPos c.widen (.inr (.inr s))) = 1 := by
  apply coeff_outside
  right
  change m + 1 < ((blockPos .sp c.widen s.1 s.2).rev : ℕ)
  have h := LeviBlocks.blockPos_lt_last (b := .sp) c.widen s.1 s.2
  have := SplitBC.last_le c
  rw [EvenOrthogonal.Cuts.last_widen] at h
  rw [Fin.val_rev]
  simp only [size]
  omega

private theorem coeff_middle (i : Index .sp (m + 1 - c.widen.last)) :
    gramCoeff m d (LeviBlocks.cellPos c.widen (.inr (.inl i))) =
      gramCoeff (m - c.last) d ((resCoord c).symm i) := by
  change gramCoeff m d (middlePos .sp c.widen i) = _
  have h := SplitBC.last_le c
  have hi : ((resCoord c).symm i : ℕ) = i := rfl
  have hw : c.widen.last = c.last := rfl
  have h₁ : middlePos .sp c.widen i = mid m ↔ (resCoord c).symm i = mid (m - c.last) := by
    rw [Fin.ext_iff, Fin.ext_iff, val_mid, val_mid, LeviBlocks.middlePos_val, hi]
    omega
  have h₂ : middlePos .sp c.widen i = mid' m ↔ (resCoord c).symm i = mid' (m - c.last) := by
    rw [Fin.ext_iff, Fin.ext_iff, val_mid', val_mid', LeviBlocks.middlePos_val, hi]
    omega
  simp only [gramCoeff, h₁, h₂]

private theorem pair_cell (s : LeviBlocks.Coord .sp c.widen) :
    pairPerm m (LeviBlocks.cellPos c.widen s) =
      LeviBlocks.cellPos c.widen (evenSwap c false s) :=
  evenPerm_cellPos c false s

theorem twist_block (a : c.widen.Blocks F) (h : GL (Coord (m - c.last)) F) :
    SelfDualBlocks.twist (gramUnit m d) (LeviBlocks.leviHom .sp c.widen F (a, resEquiv c F h)) =
      LeviBlocks.leviHom .sp c.widen F
        (a, resEquiv c F (SelfDualBlocks.twist (gramUnit (m - c.last) d) h)) := by
  ext x y
  obtain ⟨s, rfl⟩ := LeviBlocks.cellPos_surjective c.widen x
  obtain ⟨t, rfl⟩ := LeviBlocks.cellPos_surjective c.widen y
  rw [EvenOrthogonal.MatrixModel.gramUnit, EvenOrthogonal.MatrixModel.Comparison.twist_monomial_apply,
    ← map_inv (LeviBlocks.leviHom .sp c.widen F), Prod.inv_mk, pair_cell, pair_cell,
    LeviBlocks.leviHom_apply, LeviBlocks.leviHom_apply]
  rcases s with s | i | s <;> rcases t with t | j | t
  · simp [evenSwap, coeff_left, LeviBlocks.coordMatrix_inl, LeviBlocks.coordMatrix_inr]
  · simp [evenSwap, LeviBlocks.coordMatrix]
  · simp [evenSwap, LeviBlocks.coordMatrix]
  · simp [evenSwap, LeviBlocks.coordMatrix]
  · simp only [coeff_middle, evenSwap, LeviBlocks.coordMatrix_mid, ← map_inv, resEquiv_apply,
      Equiv.symm_apply_apply, EvenOrthogonal.MatrixModel.gramUnit,
      EvenOrthogonal.MatrixModel.Comparison.twist_monomial_apply]
    rfl
  · simp [evenSwap, LeviBlocks.coordMatrix]
  · simp [evenSwap, LeviBlocks.coordMatrix]
  · simp [evenSwap, LeviBlocks.coordMatrix]
  · simp [evenSwap, coeff_right, LeviBlocks.coordMatrix_inl, LeviBlocks.coordMatrix_inr]

/-- Membership of the block matrix in the special orthogonal group reduces
to the corresponding condition on the residual block. -/
theorem block_mem_points_iff (a : c.widen.Blocks F) (h : GL (Coord (m - c.last)) F) :
    LeviBlocks.leviHom .sp c.widen F (a, resEquiv c F h) ∈ points m d ↔
      h ∈ points (m - c.last) d := by
  simp only [EvenOrthogonal.MatrixModel.mem_points_iff, twist_block,
    (LeviBlocks.leviHom_injective c.widen).eq_iff, Prod.mk.injEq, true_and,
    (resEquiv c F).injective.eq_iff, MonoidHom.mem_ker, Units.ext_iff,
    Matrix.GeneralLinearGroup.val_det_apply, Units.val_one, LeviBlocks.det_leviHom]
  exact and_congr_right fun _ => iff_of_eq (congrArg (· = (1 : F))
    (Matrix.det_reindex_self (resCoord c) h.val))

end Field

open _root_.Langlands.Global.ClassicalMatrixModel
  (LeviBlockFamily leviBlockHom cutWeight leviBlockHom_apply_eq_zero
  infiniteEval finiteEval adele_ext map_leviBlockHom leviBlockHom_eq_leviHom)

section Blocks

variable {m : ℕ} (c : EvenOrthogonal.Cuts m)

/-- The reindexing of the residual block, also over non-field coefficient rings. -/
def residualEquiv (R : Type*) [CommRing R] :
    GL (Coord (m - c.last)) R ≃* GL (Index .sp (m + 1 - c.widen.last)) R :=
  Units.mapEquiv (Matrix.reindexAlgEquiv R R (resCoord c)).toRingEquiv.toMulEquiv

theorem map_residualEquiv {R L : Type*} [CommRing R] [Field L] (f : R →+* L)
    (h : GL (Coord (m - c.last)) R) :
    Matrix.GeneralLinearGroup.map f (residualEquiv c R h) =
      resEquiv c L (Matrix.GeneralLinearGroup.map f h) := by
  ext i j
  rfl

variable {K : Type u} [Field K] [NumberField K] (d : Kˣ)

/-- Evaluate both defining equations at a homomorphism to a field. -/
theorem map_equations_iff {A : Type u} [CommRing A] [Algebra K A]
    {L : Type u} [Field L] [NeZero (2 : L)] (f : A →+* L) (g : GL (Coord m) A) :
    Matrix.GeneralLinearGroup.map f g ∈
        points m (Units.map (f.comp (algebraMap K A)).toMonoidHom d) ↔
      f.mapMatrix (g.valᵀ * (gram K m d).map (algebraMap K A) * g.val) =
        f.mapMatrix ((gram K m d).map (algebraMap K A)) ∧ f g.val.det = 1 := by
  rw [mem_points_iff]
  have hG : ((gram K m d).map (algebraMap K A)).map f =
      gram L m (Units.map (f.comp (algebraMap K A)).toMonoidHom d) := by
    rw [Matrix.map_map]
    exact (gram_map_eq (d := d) (d' := Units.map (f.comp (algebraMap K A)).toMonoidHom d)
      (f.comp (algebraMap K A)) (RingHom.id L) rfl).trans (by simp)
  rw [map_mul, map_mul, RingHom.map_det]
  simp only [RingHom.mapMatrix_apply, Matrix.transpose_map, hG, forall_const]
  rfl

/-- The adelic block matrix satisfies the isometry and determinant equations,
as seen by evaluation at all places. -/
theorem leviBlockHom_mem_subgroup (a : LeviBlockFamily c.widen (AdeleRing (𝓞 K) K))
    {h : GL (Coord (m - c.last)) (AdeleRing (𝓞 K) K)}
    (hh : h ∈ FormIsometry.subgroup (R := CommRingCat.of K) (gram K (m - c.last) d)
      True (AdeleRing (𝓞 K) K)) :
    leviBlockHom .sp c.widen (AdeleRing (𝓞 K) K) (a, residualEquiv c _ h) ∈
      FormIsometry.subgroup (R := CommRingCat.of K) (gram K m d) True (AdeleRing (𝓞 K) K) := by
  let g := leviBlockHom .sp c.widen (AdeleRing (𝓞 K) K) (a, residualEquiv c _ h)
  have key {L : Type u} [Field L] [NeZero (2 : L)] (f : AdeleRing (𝓞 K) K →+* L) :
      Matrix.GeneralLinearGroup.map f g ∈
        points m (Units.map (f.comp (algebraMap K _)).toMonoidHom d) := by
    dsimp only [g]
    rw [map_leviBlockHom, leviBlockHom_eq_leviHom]
    dsimp only
    rw [map_residualEquiv, block_mem_points_iff, map_equations_iff]
    rw [FormIsometry.mem_subgroup_iff] at hh
    exact ⟨congrArg f.mapMatrix hh.1, (congrArg f (hh.2 trivial)).trans (map_one f)⟩
  have eval {L : Type u} [Field L] (f : AdeleRing (𝓞 K) K →+* L) :
      f.mapMatrix (g.valᵀ * (gram K m d).map (algebraMap K _) * g.val) =
        f.mapMatrix ((gram K m d).map (algebraMap K (AdeleRing (𝓞 K) K))) ∧ f g.val.det = 1 := by
    let _ : NeZero (2 : L) :=
      ⟨by simpa only [map_ofNat] using
        (map_ne_zero (f.comp (algebraMap K _))).mpr (by norm_num : (2 : K) ≠ 0)⟩
    exact (map_equations_iff d f g).mp (key f)
  have hi := fun w => eval (infiniteEval K w)
  have hf := fun v => eval (finiteEval K v)
  rw [FormIsometry.mem_subgroup_iff]
  refine ⟨?_, fun _ => ?_⟩
  · ext x y
    exact adele_ext K (fun w => congrFun (congrFun (hi w).1 x) y)
      (fun v => congrFun (congrFun (hf v).1 x) y)
  · exact adele_ext K (fun w => (hi w).2.trans (map_one _).symm)
      (fun v => (hf v).2.trans (map_one _).symm)

variable (K m) in
/-- The block homomorphism into the matrix description of the standard Levi. -/
def leviFamilyHom :
    LeviBlockFamily c.widen (AdeleRing (𝓞 K) K) ×
        FormIsometry.subgroup (R := CommRingCat.of K) (gram K (m - c.last) d)
          True (AdeleRing (𝓞 K) K) →*
      FormIsometry.leviFamily (R := CommRingCat.of K) (gram K m d) True
        (cutWeight .sp (m + 1) c.widen) (CommAlgCat.of K (AdeleRing (𝓞 K) K)) where
  toFun p :=
    ⟨⟨⟨leviBlockHom .sp c.widen (AdeleRing (𝓞 K) K) (p.1, residualEquiv c _ p.2.val),
          leviBlockHom_mem_subgroup c d p.1 p.2.2⟩,
        (GeneralLinear.mem_blockParabolicSubgroup _ _).2 fun i j hij =>
          leviBlockHom_apply_eq_zero c.widen _ fun h => by
            unfold cutWeight at hij
            rw [h] at hij
            exact lt_irrefl _ hij⟩,
      (GeneralLinear.mem_blockLeviSubgroup _ _).2 fun i j hij =>
        leviBlockHom_apply_eq_zero c.widen _ fun h => by
          unfold cutWeight at hij
          rw [h] at hij
          exact hij rfl⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change leviBlockHom .sp c.widen (AdeleRing (𝓞 K) K) (1, residualEquiv c _ 1) = 1
    rw [map_one]
    exact map_one _
  map_mul' p q := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change leviBlockHom .sp c.widen (AdeleRing (𝓞 K) K)
      (p.1 * q.1, residualEquiv c _ (p.2.val * q.2.val)) = _
    rw [map_mul]
    exact map_mul (leviBlockHom .sp c.widen (AdeleRing (𝓞 K) K))
      (p.1, residualEquiv c _ p.2.val) (q.1, residualEquiv c _ q.2.val)

end Blocks

/-- The adelic Levi block embedding for the quasi-split even special orthogonal group.
The general linear blocks act by their contragredients on the opposite isotropic space.
The residual group has the original discriminant. -/
def adelicLeviHom (K : Type u) [Field K] [NumberField K] (m : ℕ) (d : Kˣ)
    (c : EvenOrthogonal.Cuts m) :
    ((∀ k : c.ends,
        AdelicGroupPoints K (GeneralLinear.groupScheme (Fin (c.width k)) (CommRingCat.of K))) ×
      AdelicGroupPoints K (evenSO K (m - c.last) d)) →*
      AdelicGroupPoints K (standardLevi K m d True c) :=
  (FormIsometry.leviPointsEquiv (R := CommRingCat.of K) (gram K m d) True
      (cutWeight .sp (m + 1) c.widen) (CommAlgCat.of K (AdeleRing (𝓞 K) K))).symm.toMonoidHom.comp
    ((leviFamilyHom (K := K) (m := m) c d).comp
      (MonoidHom.prodMap
        (MonoidHom.pi fun k =>
          (GeneralLinear.affinePointsEquiv (Fin (c.width k)) (CommRingCat.of K)
            (CommAlgCat.of K (AdeleRing (𝓞 K) K))).toMonoidHom.comp (Pi.evalMonoidHom _ k))
        (FormIsometry.affinePointsEquiv (R := CommRingCat.of K) (gram K (m - c.last) d)
          True (CommAlgCat.of K (AdeleRing (𝓞 K) K))).toMonoidHom))

end Langlands.Global.EvenOrthogonalGroupScheme
