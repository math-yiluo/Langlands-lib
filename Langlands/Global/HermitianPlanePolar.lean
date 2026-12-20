import Langlands.Global.HermitianPlaneUnfolding
import Langlands.Global.HermitianFrameFourier

/-! # Polar trace duality for the orthogonal sum with a hyperbolic plane -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Langlands.Algebra Module Langlands.Automorphic.CuspidalWhittaker
open scoped TensorProduct Classical
namespace Langlands.Global.WeilSiegel
open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

variable {ι D : Type} [Fintype ι] [Ring D]
local notation "V" => ((ι → D) × D × D)

section Scalar
variable {R : Type} [CommRing R] [Algebra R D] (σ : AlgebraInvolution R D) (c : ι → D)

/-- Polarization of the regular trace of the extended Hermitian value. -/
def planePolar : V →ₗ[R] Dual R V :=
  (extendedFrameBilinear σ c + (extendedFrameBilinear σ c).flip).compr₂ (regularTrace R D)

theorem planePolar_apply (x y : V) : planePolar σ c x y =
    regularTrace R D (extendedFramePair σ c x y + extendedFramePair σ c y x) := rfl

theorem planePolar_swap (x y : V) : planePolar σ c x y = planePolar σ c y x := by
  rw [planePolar_apply,add_comm,planePolar_apply]

theorem planePolar_isometry (g : pairingIsometries R (extendedFramePair σ c)) (x y : V) :
    planePolar σ c (g.val x) (g.val y) = planePolar σ c x y := by
  rw [planePolar_apply,g.property,g.property,planePolar_apply]

theorem continuous_planePolar [TopologicalSpace R] [IsTopologicalRing R]
    [TopologicalSpace D] [IsTopologicalRing D] [IsModuleTopology R D] [Module.Finite R D]
    {Y : Type} [TopologicalSpace Y] {u w : Y → V} (hu : Continuous u) (hw : Continuous w) :
    Continuous fun y => planePolar σ c (u y) (w y) :=
  let h := IsModuleTopology.continuous_bilinear_of_finite_left (extendedFrameBilinear σ c)
  (IsModuleTopology.continuous_of_linearMap (regularTrace R D)).comp
    ((h.comp (hu.prodMk hw)).add (h.comp (hw.prodMk hu)))
end Scalar

variable [Algebra ℚ D] (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "Q" => extendedFramePair θ c
local notation "Af" => FiniteAdeles ℚ
local notation "Z" => adelicPlaneSpace ι D

/-- Character of the polar trace pairing in the two adelic factors. -/
def adelicPlanePairing (x y : Z) : Circle :=
  splitCharacter (planePolar (θ.baseChange ℝ) (fun i => (1:ℝ) ⊗ₜ[ℚ] c i) x.1 y.1)
    (planePolar (θ.baseChange Af) (fun i => (1:Af) ⊗ₜ[ℚ] c i) x.2 y.2)

theorem adelicPlanePairing_add_left (x y z : Z) :
    adelicPlanePairing θ c (x+y) z = adelicPlanePairing θ c x z * adelicPlanePairing θ c y z := by
  simp only [adelicPlanePairing,Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply,splitCharacter_add]

theorem adelicPlanePairing_add_right (x y z : Z) :
    adelicPlanePairing θ c x (y+z) = adelicPlanePairing θ c x y * adelicPlanePairing θ c x z := by
  simp only [adelicPlanePairing,Prod.fst_add,Prod.snd_add,map_add,splitCharacter_add]

variable [Module.Finite ℚ D]

theorem adelicPlanePairing_isometry (g : adelicPlaneIsometries θ c) (x y : Z) :
    adelicPlanePairing θ c (adelicPlaneAction θ c g x) (adelicPlaneAction θ c g y) =
      adelicPlanePairing θ c x y :=
  congrArg₂ splitCharacter (planePolar_isometry _ _ g.1⁻¹ x.1 y.1)
    (planePolar_isometry _ _ g.2⁻¹ x.2 y.2)

variable {d : ℕ} (e : Basis (Fin d) ℚ ((ι → D) × D × D))
section Extension
variable (S : Type) [CommRing S] [Algebra ℚ S]
local notation "t" => extendedFrameTensor (k := ℚ) (1:S)
local notation "p" => planePolar (θ.baseChange S) (fun i => (1:S) ⊗ₜ[ℚ] c i)

theorem planePolar_extension (x y : V) : p (t x) (t y) = algebraMap ℚ S (planePolar θ c x y) := by
  rw [planePolar_apply,extendedFramePair_tmul,extendedFramePair_tmul,one_mul,
    ← TensorProduct.tmul_add,regularTrace_one_tmul,planePolar_apply]

theorem planePolar_coordinates (x : planeSpaceOver ι D S) (y : V) :
    p x (t y) = ∑ i, (planeBasisOver e S).equivFun x i * algebraMap ℚ S (planePolar θ c y (e i)) := by
  rw [planePolar_swap]
  conv_lhs => rw [← (planeBasisOver e S).sum_repr x,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,planeBasisOver_apply,Basis.equivFun_apply,smul_eq_mul,planePolar_extension]
end Extension

theorem adelicPlanePairing_lattice (γ δ : planeVectorLattice ι D) : adelicPlanePairing θ c γ δ = 1 := by
  obtain ⟨x,rfl⟩ := planeVectorLatticeEquiv.surjective γ
  obtain ⟨y,rfl⟩ := planeVectorLatticeEquiv.surjective δ
  exact (congrArg₂ splitCharacter (planePolar_extension θ c ℝ x y)
    (planePolar_extension θ c Af x y)).trans (splitCharacter_diagonal _)

local notation "A" => ℝ ⊗[ℚ] D
local notation "F" => Af ⊗[ℚ] D
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : IsTopologicalRing A := IsModuleTopology.isTopologicalRing ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F

theorem continuous_adelicPlanePairing : Continuous fun x : Z × Z => adelicPlanePairing θ c x.1 x.2 := by
  unfold adelicPlanePairing
  apply continuous_splitCharacter
  · exact continuous_planePolar _ _ continuous_fst.fst continuous_snd.fst
  · exact continuous_planePolar _ _ continuous_fst.snd continuous_snd.snd

theorem adelicPlanePairing_real (x y : V) :
    adelicPlanePairing θ c (planeVectorDiagonal x) (extendedFrameTensor (k := ℚ) (1:ℝ) y,0) =
      unitExp ((planePolar θ c x y : ℚ) : ℝ) := by
  unfold adelicPlanePairing
  simp only [map_zero]
  exact (congrArg (fun a => splitCharacter a 0) (planePolar_extension θ c ℝ x y)).trans
    (splitCharacter_real _)

variable [IsSimpleRing D] (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))

include hc in
theorem planePolar_eq_two_mul (x y : V) : planePolar θ c x y = 2 * regularTrace ℚ D (Q x y) := by
  rw [planePolar_apply,map_add,← extendedFramePair_swap θ c hc x y,θ.regularTrace_apply_involution,two_mul]

include hc hu in
theorem planePolar_separating (x : V) (hx : ∀ y, planePolar θ c x y = 0) : x = 0 := by
  have hz (y) : regularTrace ℚ D (Q x y) = 0 := by
    have h := hx y
    rw [planePolar_eq_two_mul θ c hc] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  have h₁ (i : ι) : θ (x.1 i) * c i = 0 := by
    apply (regularTraceForm_nondegenerate ℚ D).1
    intro z
    simpa [extendedFramePair,diagonalPair,Pi.single_apply,mul_ite] using hz (Pi.single i z,0,0)
  have h₂ : θ x.2.1 = 0 := by
    apply (regularTraceForm_nondegenerate ℚ D).1
    intro z
    simpa [extendedFramePair,diagonalPair] using hz (0,0,z)
  have h₃ : θ x.2.2 = 0 := by
    apply (regularTraceForm_nondegenerate ℚ D).1
    intro z
    simpa [extendedFramePair,diagonalPair] using hz (0,z,0)
  have h₀ (i : ι) : θ (x.1 i) = 0 := (hu i).mul_right_cancel (by rw [h₁,zero_mul])
  exact Prod.ext (funext fun i => θ.involutive.injective ((h₀ i).trans θ.apply_zero.symm))
    (Prod.ext (θ.involutive.injective (h₂.trans θ.apply_zero.symm))
      (θ.involutive.injective (h₃.trans θ.apply_zero.symm)))

include hc hu in
theorem adelicPlanePairing_separating (γ : planeVectorLattice ι D) (hγ : γ ≠ 0) :
    ∃ y, adelicPlanePairing θ c γ y ≠ 1 := by
  obtain ⟨x,rfl⟩ := planeVectorLatticeEquiv.surjective γ
  have hn : ¬ ∀ y, planePolar θ c x y = 0 := by
    intro h
    exact hγ (by rw [planePolar_separating θ c hc hu x h,map_zero])
  obtain ⟨y,hy⟩ := not_forall.mp hn
  let w := ((1/2:ℚ) / planePolar θ c x y) • y
  refine ⟨(extendedFrameTensor (k := ℚ) (1:ℝ) w,0),?_⟩
  rw [planeVectorLatticeEquiv_apply,adelicPlanePairing_real,Ne,unitExp_eq_one_iff]
  rintro ⟨m,hm⟩
  unfold w at hm
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hy] at hm
  norm_num at hm
  have h₀ : (0:ℝ) < m := by linarith
  have h₁ : (m:ℝ) < 1 := by linarith
  have : 0 < m := by exact_mod_cast h₀
  have : m < 1 := by exact_mod_cast h₁
  omega

/-- The polar form identifies rational plane vectors with the linear dual. -/
def planePolarEquiv : V ≃ₗ[ℚ] Dual ℚ V :=
  LinearEquiv.ofInjectiveOfFinrankEq (planePolar θ c) (by
    intro x y he
    apply sub_eq_zero.mp
    apply planePolar_separating θ c hc hu
    intro z
    have hz : planePolar θ c (x-y) = 0 := by rw [map_sub,he,sub_self]
    exact DFunLike.congr_fun hz z) Subspace.dual_finrank_eq.symm

/-- Coordinates of rational frequencies in the trace dual of a basis. -/
def planeDualCoordinates : V ≃ₗ[ℚ] (Fin d → ℚ) :=
  (planePolarEquiv θ c hc hu).trans e.dualBasis.equivFun

theorem planeDualCoordinates_apply (y : V) (i : Fin d) :
    planeDualCoordinates θ c e hc hu y i = planePolar θ c y (e i) := by
  rw [planeDualCoordinates,LinearEquiv.trans_apply,Basis.equivFun_apply,Basis.dualBasis_repr]
  rfl

theorem planeRow_pairing (x : Z) (y : V) :
    (adelicPlanePairing θ c x (planeVectorDiagonal y) : ℂ) =
      pairingCharacter ℚ (standardCharacter ℚ) d (rationalRow d (planeDualCoordinates θ c e hc hu y))
        (planeRow e x) := by
  let u := (planeBasisOver e ℝ).equivFun x.1
  let w := (planeBasisOver e Af).equivFun x.2
  let a := planeDualCoordinates θ c e hc hu y
  change (splitCharacter (planePolar (θ.baseChange ℝ) (fun i => (1:ℝ) ⊗ₜ[ℚ] c i) x.1
    (extendedFrameTensor (k := ℚ) (1:ℝ) y)) (planePolar (θ.baseChange Af) (fun i => (1:Af) ⊗ₜ[ℚ] c i)
    x.2 (extendedFrameTensor (k := ℚ) (1:Af) y)) : ℂ) =
      standardCharacter ℚ (∑ i, joinAdele (u i,w i) * algebraMap ℚ (Adeles ℚ) (a i))
  rw [planePolar_coordinates θ c e ℝ,planePolar_coordinates θ c e Af,← joinAdele_dot,joinAdele_character]
  simp only [a,u,w,planeDualCoordinates_apply]

end Langlands.Global.WeilSiegel
