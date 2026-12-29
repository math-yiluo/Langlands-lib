import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallImages
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactVolume
import Langlands.Representation.RealReductive.LeviInnerType

/-! # The diagonal subgroup in a minimal split chart -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LinearLieGroup
open scoped Matrix ComplexConjugate
open private exp_surj from Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitGeneric
open private upper_lower from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallImages
open private braid diag_mul from Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeImages
open private diag_one from Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactVolume

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {F : Type*} [RCLike F]
  {ι : SL2.G F →ₜ* G} (p : SplitRadical ι P) {w : WeylLift P P}

private theorem fixes_kernel {α : Module.Dual ℝ P.splitPart} {X : P.splitPart} (hx : α X = 0)
    {Y : R.lieAlgebra} (hy : (Y : 𝔸) ∈ P.rootSpace α) : R.ad (R.exp Y) X = X := by
  have he := (P.mem_rootSpace.mp hy).2 X
  rw [hx, zero_smul] at he
  have hc : Commute (Y : 𝔸) (X : 𝔸) := (sub_eq_zero.mp he).symm
  have hc' : Commute (R.toUnits (R.exp Y)).val (X : 𝔸) := by
    rw [R.coe_toUnits_exp]
    exact hc.exp_left
  rw [R.ad_apply, hc'.eq, mul_assoc, Units.mul_inv, mul_one]

include p

private theorem fixes_wall (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep)
    (X : P.splitPart) (hx : p.root X = 0) (x : Fˣ) : R.ad (ι (sl2Diag x)) X = X := by
  have hu (a : F) : R.ad (ι (sl2Upper a)) X = X := by
    obtain ⟨Y,hy,he⟩ := exp_surj P (p.unipotent a)
    rw [← he]
    exact fixes_kernel hx (by rwa [p.rootSpace_eq hP])
  have hl (a : F) : R.ad (ι (sl2Lower a)) X = X := by
    have hn : ι (sl2Lower a) ∈ P.oppositePair.nilradicalSubgroup := by
      apply (p.conjugate_mem hP hw _).mp
      have he := congrArg ι (upper_lower a)
      rw [map_mul, map_mul, hw] at he
      rw [he, mul_inv_cancel_right]
      exact p.unipotent _
    obtain ⟨Y,hy,he⟩ := exp_surj P.oppositePair hn
    rw [← he]
    exact fixes_kernel (show (-p.root) X = 0 by rw [LinearMap.neg_apply,hx,neg_zero])
      (by rwa [p.opposite_rootSpace_eq hP])
  have hd (a : Fˣ) : R.ad (ι (sl2Diag a * sl2Weyl)) X = X := by
    rw [← braid, map_mul, map_mul, R.ad_mul, hu, R.ad_mul, hl, hu]
  have hw' := hd 1
  rw [diag_one, one_mul] at hw'
  have he := hd x
  rwa [map_mul, R.ad_mul, hw'] at he

private theorem fixes_axis (x : Fˣ) : R.ad (ι (sl2Diag x)) p.H = p.H := by
  have hc : Commute (p.H : 𝔸) (R.toUnits (ι (sl2Diag x))).val := by
    apply commute_of_forall_exp_smul
    intro t
    have he : Commute (ι (sl2Diag (splitScale F t))) (ι (sl2Diag x)) := by
      refine Commute.map ?_ ι
      show sl2Diag (splitScale F t) * sl2Diag x = sl2Diag x * sl2Diag (splitScale F t)
      rw [diag_mul, diag_mul, mul_comm]
    rw [p.diagonal, P.coe_splitPartExp] at he
    have he' := congrArg (fun g => (R.toUnits g).val) he.eq
    simp only [map_mul, Units.val_mul, R.coe_toUnits_exp] at he'
    exact he'
  rw [R.ad_apply, hc.symm.eq, mul_assoc, Units.mul_inv, mul_one]

/-- The entire diagonal centralizes the split part, even when it has a central summand. -/
theorem diagonal_mem_levi (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) (x : Fˣ) :
    ι (sl2Diag x) ∈ P.leviSubgroup := by
  intro X hX
  let c := p.root ⟨X,hX⟩ / 2
  have hc : p.root (⟨X,hX⟩ - c • p.H) = 0 := by
    dsimp only [c]
    rw [map_sub, map_smul, smul_eq_mul, p.eval p.root_positive, div_mul_cancel₀ _ two_ne_zero, sub_self]
  have he := p.fixes_wall hP hw _ hc x
  change R.ad (ι (sl2Diag x)) (X - c • (p.H : 𝔸)) = X - c • (p.H : 𝔸) at he
  rwa [map_sub, map_smul, p.fixes_axis, sub_left_inj] at he

private theorem diagonal_compact (x : Fˣ) (hx : ‖(x : F)‖ = 1) : ι (sl2Diag x) ∈ R.maximalCompact := by
  have e (y : Fˣ) (hy : ‖(y : F)‖ = 1) : conj (y : F) * (y : F) = 1 := by
    rw [mul_comm, RCLike.mul_conj, hy, RCLike.ofReal_one, one_pow]
  have h := e x hx
  have hi := e x⁻¹ (by rw [Units.val_inv_eq_inv_val, norm_inv, hx, inv_one])
  simp only [Units.val_inv_eq_inv_val, map_inv₀] at hi
  apply p.compact
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h, hi]

theorem diagonal_mem_zero (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep)
    (x : Fˣ) (hx : ‖(x : F)‖ = 1) : ι (sl2Diag x) ∈ P.zeroLeviSubgroup :=
  ⟨p.diagonal_mem_levi hP hw x, fun χ hχ =>
    P.sq_eq_one_of_mem_maximalCompact χ hχ _ (p.diagonal_compact x hx)⟩

/-- The coroot homomorphism into the full Levi in the given chart. -/
def leviDiagonal (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) : Fˣ →* P.leviSubgroup where
  toFun x := ⟨_,p.diagonal_mem_levi hP hw x⟩
  map_one' := Subtype.ext (by
    change ι (sl2Diag (1 : Fˣ)) = 1
    rw [diag_one, map_one])
  map_mul' x y := Subtype.ext (by
    change ι (sl2Diag (x*y)) = ι (sl2Diag x) * ι (sl2Diag y)
    rw [← diag_mul, map_mul])

/-- Restrict the chart diagonal to norm-one units and the zero Levi. -/
def unitDiagonal (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep)
    (x : Fˣ) (hx : ‖(x : F)‖ = 1) : P.zeroLeviSubgroup :=
  ⟨p.leviDiagonal hP hw x, p.diagonal_mem_zero hP hw x hx⟩

theorem unitDiagonal_inv (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep)
    (x : Fˣ) (hx : ‖(x : F)‖ = 1) :
    p.unitDiagonal hP hw x⁻¹ (by rw [Units.val_inv_eq_inv_val,norm_inv,hx,inv_one]) =
      (p.unitDiagonal hP hw x hx)⁻¹ :=
  Subtype.ext (congrArg (fun m : P.leviSubgroup => (m : G)) (map_inv (p.leviDiagonal hP hw) x))

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical
