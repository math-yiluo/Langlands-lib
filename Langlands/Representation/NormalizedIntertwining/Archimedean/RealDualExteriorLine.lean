import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorCovariant

/-! # The two lines of the shifted dual on the paired rank-two parabolic -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation.Singleton
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive HighestStep VoganThetaParabolic
open scoped Matrix
open private grade0 grade1 fixes from Langlands.Representation.NormalizedIntertwining.Archimedean.RealPositiveSingletonHead
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "σ" => mergedComplexLeviPairing 1
local notation "hσ" => mergedComplexLeviPairing_involutive 1
local notation "e" => mergedComplexLeviGrade 1
local notation "E" => glRealPairedLieMatrix σ hσ
local notation "P" => blockPairedBasisUnit σ hσ
local notation "V" => Fin 2 → ℂ
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "L" => RealReductiveGroup.complexLieAlgebra (glReal 2)
local notation "F" => shiftedWedgePair 2 1 (1/2)
local notation "H" => LieEquiv.symm (E) (!![1,0;0,-1] : M)

private def pairedVec : (V) ≃ₗ[ℂ] (V) where
  toLinearMap := Matrix.toLinAlgEquiv' ((P) : M)
  invFun v := (↑((P)⁻¹) : M) *ᵥ v
  left_inv v := by
    change (↑((P)⁻¹) : M) *ᵥ (((P) : M) *ᵥ v) = v
    rw [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec]
  right_inv v := by
    change ((P) : M) *ᵥ ((↑((P)⁻¹) : M) *ᵥ v) = v
    rw [Matrix.mulVec_mulVec,Units.mul_inv,Matrix.one_mulVec]

private def toWedge : (V) ≃ₗ[ℂ] Wedge 2 1 :=
  pairedVec.trans (exteriorPower.oneEquiv ℂ (V)).symm

private theorem wedgeLie (Y : L) (x : V) :
    exteriorPowerDerivation 1 (standardLie 2 Y) (toWedge x) = toWedge (E Y *ᵥ x) := by
  have hw : toWedge x = exteriorPower.ιMulti ℂ 1 (fun _ => pairedVec x) := by
    apply (exteriorPower.oneEquiv ℂ (V)).injective
    rw [exteriorPower.oneEquiv_ιMulti]
    exact (exteriorPower.oneEquiv ℂ (V)).apply_symm_apply _
  rw [hw,exteriorPowerDerivation_apply_ιMulti,Fin.sum_univ_one]
  apply (exteriorPower.oneEquiv ℂ (V)).injective
  rw [exteriorPower.oneEquiv_ιMulti,Function.update_self]
  change standardLie 2 Y (pairedVec x) = exteriorPower.oneEquiv ℂ (V)
    ((exteriorPower.oneEquiv ℂ (V)).symm (pairedVec (E Y *ᵥ x)))
  rw [LinearEquiv.apply_symm_apply]
  change realOrdinaryLieMatrix 2 Y *ᵥ (((P) : M) *ᵥ x) = ((P) : M) *ᵥ
    (((↑((P)⁻¹) : M) * realOrdinaryLieMatrix 2 Y * ((P) : M)) *ᵥ x)
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← mul_assoc,← mul_assoc,Units.mul_inv,one_mul]

private theorem trace_paired (Y : L) :
    traceCharacter 2 (1/2) Y = (E Y 0 0 + E Y 1 1) / 2 := by
  have h : (E Y).trace = (realOrdinaryLieMatrix 2 Y).trace := by
    change ((↑((P)⁻¹) : M) * realOrdinaryLieMatrix 2 Y * ((P) : M)).trace = _
    rw [Matrix.trace_mul_comm,← mul_assoc,Units.mul_inv,one_mul]
  change (realOrdinaryLieMatrix 2 Y).trace * (1/2) = _
  rw [← h,Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.diag_apply]
  ring

private def coord (i : Fin 2) : (F).Space →ₗ[ℂ] ℂ :=
  Module.Dual.eval ℂ (Wedge 2 1) (toWedge (Pi.single i 1))

private theorem coord_ext {x y : (F).Space} (h₀ : coord 0 x = coord 0 y)
    (h₁ : coord 1 x = coord 1 y) : x = y := by
  apply LinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := toWedge.surjective w
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp
  change x (toWedge v) = y (toWedge v)
  rw [hv,map_add,map_smul,map_smul,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  exact congrArg₂ (· + ·) (congrArg (v 0 • ·) h₀) (congrArg (v 1 • ·) h₁)

private theorem coord_lie (Y : L) (x : (F).Space) (i : Fin 2) :
    coord i ((F).lieAction Y x) = -(E Y 0 i * coord 0 x + E Y 1 i * coord 1 x) +
      ((E Y 0 0 + E Y 1 1) / 2) * coord i x := by
  have h : E Y *ᵥ Pi.single i 1 = E Y 0 i • Pi.single 0 1 + E Y 1 i • Pi.single 1 1 := by
    rw [Matrix.mulVec_single_one]
    ext j
    fin_cases j <;> simp
  change -x (exteriorPowerDerivation 1 (standardLie 2 Y) (toWedge (Pi.single i 1))) +
    traceCharacter 2 (1/2) Y * coord i x = _
  rw [wedgeLie,h,trace_paired,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
  rfl

/-- Half the difference of the diagonal entries in the paired basis. -/
def halfGap (Y : L) : ℂ := (E Y 0 0 - E Y 1 1) / 2

private theorem kernel_lie (Y : L) (hY : E Y 1 0 = 0) (x : (F).Space) (hx : coord 0 x = 0) :
    (F).lieAction Y x = halfGap Y • x := by
  apply coord_ext <;> rw [coord_lie,map_smul,smul_eq_mul]
  · simp [hx,hY]
  · rw [hx,halfGap]
    ring

private theorem kernel_weight (x : (F).Space) : coord 0 x = 0 ↔ (F).lieAction (H) x = x := by
  constructor
  · intro hx
    rw [kernel_lie _ (by rw [LieEquiv.apply_symm_apply]; rfl) x hx,halfGap,
      LieEquiv.apply_symm_apply]
    norm_num
  · intro hx
    have h := coord_lie (H) x 0
    rw [hx,LieEquiv.apply_symm_apply] at h
    norm_num at h
    linear_combination h / 2

/-- Restriction of the shifted dual to the paired upper triangular parabolic
has a quotient of weight minus the half gap and kernel of opposite weight. -/
def RealDualExteriorLine : Prop :=
  ∀ (Q : VoganThetaParabolic (glReal 2)),
    (∀ Y, Y ∈ Q.lie ↔ (E Y).BlockTriangular (OrderDual.toDual ∘ e)) →
    ∃ (T : ModuleRep.{0,0,0} Q.parabolicPair) (f : (Q.restrictCoefficient (F)).Space →ₗ[ℂ] T.Space),
      (Q.restrictCoefficient (F)).Intertwines T f ∧ Function.Surjective f ∧
      Nonempty (T.Space ≃ₗ[ℂ] ℂ) ∧
      (∀ Y x, T.lieAction Y x = -halfGap Y.val • x) ∧
      ∀ Y x, f x = 0 → (Q.restrictCoefficient (F)).lieAction Y x = halfGap Y.val • x

#check RealDualExteriorLine

theorem realDualExteriorLine : RealDualExteriorLine := by
  intro Q hQ
  let R := Q.restrictCoefficient (F)
  let S := LinearMap.ker (coord 0)
  have hY (Y : Q.lie) : E Y.val 1 0 = 0 :=
    (hQ _).mp Y.property (show e 1 < e 0 by rw [grade0,grade1]; decide)
  have hk (k) : S ≤ S.comap (R.groupAction k) := by
    intro x hx
    change coord 0 (R.groupAction k x) = 0
    rw [kernel_weight]
    let g := Q.levi.compactInclusion k
    have hg : (glReal 2).harishChandraPair.ad g (H) = H := (fixes Q hQ g).mp k.val.prop
    have h := (F).isGKModule.2.2.2 g (H) x
    rw [hg,(kernel_weight x).mp hx] at h
    exact h.symm
  have hl (Y) : S ≤ S.comap (R.lieAction Y) := by
    intro x hx
    change (F).lieAction Y.val x ∈ S
    rw [kernel_lie _ (hY Y) x hx]
    exact S.smul_mem _ hx
  let T : ModuleRep.{0,0,0} Q.parabolicPair := {
    Space := R.Space ⧸ S
    groupAction := R.groupAction.quotient S hk
    lieAction := quotientLieAction R.lieAction S hl
    isGKModule := isGKModule_quotient Q.parabolicPair R.isGKModule S hk hl }
  have hc : Function.Surjective (coord 0) := by
    intro z
    refine ⟨z • (LinearMap.proj 0).comp toWedge.symm.toLinearMap,?_⟩
    rw [map_smul]
    change z * toWedge.symm (toWedge (Pi.single 0 1)) 0 = z
    simp
  refine ⟨T,S.mkQ,⟨fun _ _ => rfl, fun _ _ => rfl⟩,S.mkQ_surjective,
    ⟨(coord 0).quotKerEquivOfSurjective hc⟩,?_,?_⟩
  · intro Y v
    obtain ⟨x,rfl⟩ := S.mkQ_surjective v
    change S.mkQ ((F).lieAction Y.val x) = _
    rw [← map_smul,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    change coord 0 (_ - _) = 0
    rw [map_sub,coord_lie,map_smul,smul_eq_mul,hY Y,halfGap]
    ring
  · intro Y x hx
    exact kernel_lie _ (hY Y) x ((Submodule.Quotient.mk_eq_zero S).mp hx)

end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation.Singleton
