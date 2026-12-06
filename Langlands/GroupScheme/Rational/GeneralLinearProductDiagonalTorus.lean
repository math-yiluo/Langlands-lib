import Langlands.GroupScheme.GeneralLinearProduct
import Langlands.GroupScheme.IntegralModel.Multiplicative
import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.ProductProperties
import Langlands.GroupScheme.Reductive.GeneralLinearDiagonal
import Langlands.GroupScheme.Torus.Split

/-! # The diagonal torus of a product of general linear groups and a scalar torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GeneralLinearProduct

variable (n : ℕ) (I : Type u) [Finite I] (R : CommRingCat.{u})

/-- Diagonal matrix coordinates, together with the scalar coordinate indexed by `none`. -/
abbrev diagonalFactorTorus : CommGroupScheme (Spec R) :=
  splitTorus.commGroupScheme (Spec R) (Option (I × Fin n))

local notation "𝕋" => diagonalFactorTorus n I R
local notation "𝔾" => groupScheme n I R
local notation "coords" => Option (I × Fin n)

private def diagonalPoints (T : Over (Spec R)) : (T ⟶ (𝕋).X) →* (T ⟶ (𝔾).X) :=
  (pointsEquiv n I R T).symm.toMonoidHom.comp
    (({
      toFun := fun t => (fun i => GeneralLinear.diagonalTorusUnits.{u} (Fin n) _
        (fun j => t (some (i, j.down))), t none)
      map_one' := by
        apply Prod.ext
        · funext i
          exact map_one (GeneralLinear.diagonalTorusUnits.{u} (Fin n) _)
        · rfl
      map_mul' := by
        intro t s
        apply Prod.ext
        · funext i
          exact map_mul (GeneralLinear.diagonalTorusUnits.{u} (Fin n) _) _ _
        · rfl
    } : (coords → Γ(T.left, ⊤)ˣ) →* _).comp
      (splitTorus.pointsEquiv coords T).toMonoidHom)

private theorem diagonalPoints_coordinates (T : Over (Spec R)) (s : T ⟶ (𝕋).X) :
    pointsEquiv n I R T (diagonalPoints n I R T s) =
      (fun i => GeneralLinear.diagonalTorusUnits.{u} (Fin n) _
        (fun j => splitTorus.pointsEquiv coords T s (some (i, j.down))),
        splitTorus.pointsEquiv coords T s none) :=
  MulEquiv.apply_symm_apply _ _

private theorem diagonalPoints_naturality {T T' : Over (Spec R)} (a : T' ⟶ T) (x : T ⟶ (𝕋).X) :
    diagonalPoints n I R T' (a ≫ x) = a ≫ diagonalPoints n I R T x := by
  apply (pointsEquiv n I R _).injective
  rw [pointsEquiv_naturality, diagonalPoints_coordinates, diagonalPoints_coordinates,
    splitTorus.pointsEquiv_naturality]
  apply Prod.ext
  · funext i
    exact (GeneralLinear.map_diagonalTorusUnits _ _).symm
  · rfl

/-- The diagonal embedding into every general linear factor, with the scalar unchanged. -/
def diagonalFactorInclusion : (𝕋).toGrp ⟶ 𝔾 :=
  homOfPoints (diagonalPoints n I R) (diagonalPoints_naturality n I R)

/-- The coordinate description holds for points over all test schemes. -/
theorem pointsEquiv_diagonalFactorInclusion (T : Over (Spec R)) (s : T ⟶ (𝕋).X) :
    pointsEquiv n I R T (s ≫ (diagonalFactorInclusion n I R).hom.hom) =
      (fun i => GeneralLinear.diagonalTorusUnits.{u} (Fin n) _
        (fun j => splitTorus.pointsEquiv coords T s (some (i, j.down))),
        splitTorus.pointsEquiv coords T s none) := by
  simp only [diagonalFactorInclusion, comp_homOfPoints]
  exact diagonalPoints_coordinates n I R T s

private theorem diagonalFactorInclusion_mono :
    Mono (diagonalFactorInclusion n I R).hom.hom := by
  constructor
  intro T x y h
  apply (splitTorus.pointsEquiv coords T).injective
  have hc := congrArg (pointsEquiv n I R T) h
  rw [pointsEquiv_diagonalFactorInclusion, pointsEquiv_diagonalFactorInclusion] at hc
  funext j
  cases j with
  | none => exact congrArg Prod.snd hc
  | some ij =>
    have he := congrFun (congrArg Prod.fst hc) ij.1
    exact congrFun (GeneralLinear.diagonalTorusUnits_injective.{u} he) ⟨ij.2⟩

private theorem mem_range_diagonalFactorInclusion {T : Over (Spec R)} (x : T ⟶ (𝔾).X) :
    x ∈ (SubgroupFunctor.range (diagonalFactorInclusion n I R)).carrier T ↔
      ∀ i, GeneralLinear.IsDiagonalGL ((pointsEquiv n I R T x).1 i) := by
  rw [SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨s, rfl⟩ i
    rw [pointsEquiv_diagonalFactorInclusion]
    exact GeneralLinear.isDiagonalGL_diagonalTorusUnits _
  · intro h
    let c : coords → Γ(T.left, ⊤)ˣ := fun j =>
      j.elim (pointsEquiv n I R T x).2 fun ij => GeneralLinear.diagUnits.{u} (h ij.1) ⟨ij.2⟩
    refine ⟨(splitTorus.pointsEquiv coords T).symm c, (pointsEquiv n I R T).injective ?_⟩
    rw [pointsEquiv_diagonalFactorInclusion, MulEquiv.apply_symm_apply]
    apply Prod.ext
    · funext i
      exact GeneralLinear.diagonalTorusUnits_diagUnits.{u} (h i)
    · rfl

section Field

variable {k : Type u} [Field k] [CharZero k]

local notation "Rk" => CommRingCat.of k
local notation "B" => Spec Rk
local notation "j" => diagonalFactorInclusion n I Rk

private def diagonalEntry (i : Fin n) : kˣ :=
  Units.mk0 ((i.val : k) + 1) (by exact_mod_cast i.val.succ_ne_zero)

private def baseScalars (T : Over B) : k →+* Γ(T.left, ⊤) :=
  T.hom.appTop.hom.comp (Scheme.ΓSpecIso Rk).inv.hom

private def regularTorusPoint : 𝟙_ (Over B) ⟶ (diagonalFactorTorus n I Rk).X :=
  (splitTorus.pointsEquiv coords _).symm (fun i =>
    i.elim 1 fun ij => Units.map (baseScalars (𝟙_ (Over B))).toMonoidHom (diagonalEntry n ij.2))

private theorem regularTorusPoint_matrix (T : Over B) (i : I) :
    (((pointsEquiv n I Rk T (toUnit T ≫ regularTorusPoint n I (k := k) ≫ (j).hom.hom)).1 i) :
      Matrix (Fin n) (Fin n) Γ(T.left, ⊤)) =
      Matrix.diagonal (fun a : Fin n => baseScalars T ((a.val : k) + 1)) := by
  rw [← Category.assoc, pointsEquiv_diagonalFactorInclusion,
    GeneralLinear.coe_diagonalTorusUnits]
  congr 1
  funext a
  rw [splitTorus.pointsEquiv_naturality, regularTorusPoint, MulEquiv.apply_symm_apply]
  rfl

private theorem diagonalFactorInclusion_represents :
    ((groupScheme n I Rk).pointCentralizer
      (regularTorusPoint n I (k := k) ≫ (j).hom.hom)).IsRepresentedBy j := by
  refine ⟨diagonalFactorInclusion_mono n I Rk, range_eq_pointCentralizer _ _ ?_⟩
  intro T x hx
  rw [mem_pointCentralizer] at hx
  rw [mem_range_diagonalFactorInclusion]
  intro i a b hab
  have he := congrArg (fun y : T ⟶ (groupScheme n I Rk).X =>
    (((pointsEquiv n I Rk T y).1 i) : Matrix (Fin n) (Fin n) Γ(T.left, ⊤)) a b) hx
  simp only [map_mul, Prod.fst_mul, Pi.mul_apply, Units.val_mul,
    regularTorusPoint_matrix, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  let e := baseScalars T (((b.val : k) + 1) - ((a.val : k) + 1))
  have hu : IsUnit e := by
    apply IsUnit.map
    apply isUnit_iff_ne_zero.mpr
    rw [sub_ne_zero]
    intro h
    have hcast : (b.val : k) = (a.val : k) := add_right_cancel h
    exact hab.symm (Fin.ext (by exact_mod_cast hcast))
  let M := (pointsEquiv n I Rk T x).1 i
  have hz : (M : Matrix (Fin n) (Fin n) Γ(T.left, ⊤)) a b * e = 0 := by
    dsimp only [e]
    rw [map_sub, mul_sub, mul_comm _ (baseScalars T ((a.val : k) + 1)), he, sub_self]
  exact hu.smul_eq_zero.mp (by simpa only [smul_eq_mul, mul_comm] using hz)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The diagonal product torus is maximal in the product group in characteristic zero. -/
theorem isMaximalTorus_diagonalFactorInclusion : IsMaximalTorus j := by
  let G := groupScheme n I Rk
  let x := regularTorusPoint n I (k := k) ≫ (j).hom.hom
  let F := G.pointCentralizer x
  have hrep : F.IsRepresentedBy j := diagonalFactorInclusion_represents n I
  let P := pi fun _ : I => GeneralLinear.groupScheme (Fin n) Rk
  have hpi : IsAffineHom P.X.hom :=
    prop_pi_hom @IsAffineHom _ fun _ => inferInstance
  have : IsAffineHom G.X.hom :=
    prop_tensor_hom @IsAffineHom P.X (Gm B).X hpi (isAffineHom_gm B)
  obtain ⟨K, s, hs, hclosed⟩ := G.pointCentralizer_isClosedRepresentable x
  have hj : IsClosedSubgroup j := by
    rw [← hrep.isoOfIsRepresentedBy_hom_comp hs]
    exact (IsClosedSubgroup.of_iso (hrep.isoOfIsRepresentedBy hs)).comp hclosed
  refine ⟨(isSplitTorus_splitTorus coords).isTorus, hj, ?_⟩
  intro T t f _ ht hf
  let H := SubgroupFunctor.range t
  have htmono : Mono t.hom.hom := by
    let _ : IsClosedImmersion t.hom.hom.left := ht
    exact Over.mono_of_mono_left _
  have htrep : H.IsRepresentedBy t := ⟨htmono, rfl⟩
  have hle : H ≤ F := by
    intro U y hy
    obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    rw [mem_pointCentralizer]
    let p : U ⟶ T.X := toUnit U ≫ regularTorusPoint n I (k := k) ≫ f.hom.hom
    have hxu : toUnit U ≫ x = p ≫ t.hom.hom := by
      dsimp only [p]
      simp only [x, Category.assoc, ← Grp.comp_hom_hom, hf]
    have hcomm : z * p = p * z := mul_comm _ _
    simpa only [hxu, MonObj.mul_comp] using
      congrArg (fun w : U ⟶ T.X => w ≫ t.hom.hom) hcomm
  let g := htrep.lift hrep (fun U => Subgroup.inclusion (hle U)) (fun _ _ => rfl)
  have hg : g ≫ j = t :=
    htrep.lift_comp_eq hrep _ (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨g, hrep.hom_ext ?_, htrep.hom_ext ?_⟩
  · rw [Category.assoc, hg, hf, Category.id_comp]
  · rw [Category.assoc, hf, hg, Category.id_comp]

end Field

end Langlands.GroupScheme.GeneralLinearProduct
