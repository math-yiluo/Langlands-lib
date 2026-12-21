import Langlands.Global.HermitianDiagonalIsometries
import Langlands.Global.HermitianExtendedVolume

/-! # Diagonal isometries and nonzero level stabilizers -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module NumberField
open scoped TensorProduct Classical
namespace Langlands.Global.WeilSiegel

variable {ι D : Type} [Fintype ι] [Ring D]
local notation "W" => (Option ι → D)
section General
variable {R : Type} [CommRing R] [Algebra R D] (σ : AlgebraInvolution R D)
    (d : Option ι → D) (hd : ∀ i, IsUnit (d i)) (b : D) (hb : b + σ b = d none)
local notation "U" => pairingIsometries R (diagonalPair σ d)
local notation "K" => planeVectorStabilizer σ (d ∘ some) b
local notation "E" => planeDecomposition (ι := ι) σ (IsUnit.unit (hd none)) b hb

/-- Split off the distinguished coefficient as one of the two orthogonal
lines in the hyperbolic plane and act trivially on the other. -/
def diagonalStabilizerEquiv (hd : ∀ i, IsUnit (d i)) (hb : b + σ b = d none) : U ≃* K :=
  let e : d = fun i : Option ι => i.elim (d none) (d ∘ some) := by funext i; cases i <;> rfl
  (MulEquiv.subgroupCongr (congrArg (fun p => pairingIsometries R (diagonalPair σ p)) e)).trans
    (planeStabilizerEquiv σ (d ∘ some) (hd none).unit b hb (fun i => hd (some i)))

local notation "Φ" => diagonalStabilizerEquiv σ d b hd hb

theorem diagonalStabilizerEquiv_apply (g : U) (x : W × D) :
    (Φ g).val.val (E x) = E (g.val x.1,x.2) :=
  planeExtension_apply σ (d ∘ some) (hd none).unit b hb
    ⟨g.val,by
      change ∀ x y, _ = _
      have e : (fun i : Option ι => i.elim ((hd none).unit : D) (d ∘ some)) = d := by
        funext i; cases i <;> rfl
      rw [e]; exact g.property⟩ x

variable [TopologicalSpace R] [IsTopologicalRing R] [Module.Free R D] [Module.Finite R D]

theorem continuous_diagonalStabilizerEquiv : Continuous (Φ) := by
  let : TopologicalSpace D := moduleTopology R D
  let : IsModuleTopology R D := ⟨rfl⟩
  let : ContinuousAdd D := IsModuleTopology.toContinuousAdd R D
  apply continuous_induced_rng.mpr
  apply continuous_pairingIsometry_hom R _ ((K).subtype.comp (Φ).toMonoidHom)
  intro x
  obtain ⟨y,rfl⟩ := (E).surjective x
  change Continuous fun g : U => (Φ g).val.val (E y)
  simp only [diagonalStabilizerEquiv_apply]
  exact (IsModuleTopology.continuous_of_linearMap (E).toLinearMap).comp
    ((continuous_pairingIsometry_eval R _ y.1).prodMk continuous_const)

theorem continuous_diagonalStabilizerEquiv_symm : Continuous (Φ).symm := by
  let : TopologicalSpace D := moduleTopology R D
  let : IsModuleTopology R D := ⟨rfl⟩
  let : ContinuousAdd D := IsModuleTopology.toContinuousAdd R D
  apply continuous_pairingIsometry_hom R _ (Φ).symm.toMonoidHom
  intro x
  have he (g : K) : ((Φ).symm g).val x = ((E).symm (g.val.val (E (x,0)))).1 := by
    obtain ⟨y,rfl⟩ := (Φ).surjective g
    rw [MulEquiv.symm_apply_apply,diagonalStabilizerEquiv_apply,LinearEquiv.symm_apply_apply]
  change Continuous fun g : K => ((Φ).symm g).val x
  simp only [he]
  exact ((IsModuleTopology.continuous_of_linearMap (E).symm.toLinearMap).comp
    ((continuous_pairingIsometry_eval R _ (E (x,0))).comp continuous_subtype_val)).fst

/-- The equivalence is topological for the induced general linear topologies. -/
def diagonalStabilizerHomeomorph (hd : ∀ i, IsUnit (d i)) (hb : b + σ b = d none) : U ≃ₜ* K :=
  ⟨diagonalStabilizerEquiv σ d b hd hb, continuous_diagonalStabilizerEquiv σ d hd b hb,
    continuous_diagonalStabilizerEquiv_symm σ d hd b hb⟩
end General

variable [Algebra ℚ D] (θ : AlgebraInvolution ℚ D) (d : Option ι → D) (hd : ∀ i, IsUnit (d i))
    (b : D) (hb : b + θ b = d none)
local notation "Af" => FiniteAdeles ℚ
local notation "E" => planeDecomposition (ι := ι) θ (IsUnit.unit (hd none)) b hb
local notation "Φ" => diagonalStabilizerEquiv θ d b hd hb
section Scalar
variable (S : Type) [CommRing S] [Algebra ℚ S]
local notation "T" => (S ⊗[ℚ] D)
local notation "p" => (fun i => (1:S) ⊗ₜ[ℚ] d i)
local notation "bS" => ((1:S) ⊗ₜ[ℚ] b)
local notation "hbS" => IsDiagonalChart.planeTrace_baseChange b hb S

omit [Fintype ι] in
include hd in
theorem diagonalUnits_tmul (i : Option ι) : IsUnit ((1:S) ⊗ₜ[ℚ] d i) :=
  (hd i).map (Algebra.TensorProduct.includeRight : D →ₐ[ℚ] T)

local notation "hS" => diagonalUnits_tmul d hd S
local notation "ES" => planeDecomposition (ι := ι) (θ.baseChange S) (IsUnit.unit (hS none)) bS hbS

theorem planeDecomposition_tmul (s : S) (x : W × D) :
    extendedFrameTensor (k := ℚ) s (E x) = ES (fun i => s ⊗ₜ[ℚ] x.1 i,s ⊗ₜ[ℚ] x.2) := by
  simp only [extendedFrameTensor,planeDecomposition,LinearEquiv.coe_mk,LinearMap.coe_mk,
    AddHom.coe_mk,AlgebraInvolution.baseChange_tmul,Algebra.TensorProduct.tmul_mul_tmul,
    one_mul,TensorProduct.tmul_sub,TensorProduct.tmul_add]

theorem isPlaneExtension_diagonalStabilizerEquiv (g : pairingIsometries ℚ (diagonalPair θ d)) :
    IsPlaneExtension (Φ g) (diagonalStabilizerEquiv (θ.baseChange S) p bS hS hbS
      (extendDiagonalIsometry θ d S g)) := by
  intro s x
  obtain ⟨y,rfl⟩ := (E).surjective x
  rw [diagonalStabilizerEquiv_apply,planeDecomposition_tmul,planeDecomposition_tmul,
    diagonalStabilizerEquiv_apply,extendDiagonalIsometry_tmul]
end Scalar

variable [Module.Finite ℚ D]

/-- The real and finite adelic isomorphisms together. -/
def adelicDiagonalStabilizerEquiv (hd : ∀ i, IsUnit (d i)) (hb : b + θ b = d none) :
    adelicDiagonalIsometries θ d ≃ₜ* adelicPlaneStabilizer θ (d ∘ some) b := by
  let r := diagonalStabilizerHomeomorph (θ.baseChange ℝ) (fun i => (1:ℝ) ⊗ₜ[ℚ] d i)
    ((1:ℝ) ⊗ₜ[ℚ] b) (diagonalUnits_tmul d hd ℝ) (IsDiagonalChart.planeTrace_baseChange b hb ℝ)
  let f := diagonalStabilizerHomeomorph (θ.baseChange Af) (fun i => (1:Af) ⊗ₜ[ℚ] d i)
    ((1:Af) ⊗ₜ[ℚ] b) (diagonalUnits_tmul d hd Af) (IsDiagonalChart.planeTrace_baseChange b hb Af)
  exact ⟨r.toMulEquiv.prodCongr f.toMulEquiv, r.continuous.prodMap f.continuous,
    r.symm.continuous.prodMap f.symm.continuous⟩

theorem map_diagonalIsometryDiagonal_stabilizer :
    (diagonalIsometryDiagonal θ d).range.map (adelicDiagonalStabilizerEquiv θ d b hd hb).toMonoidHom =
      planeDiagonal θ (d ∘ some) b := by
  ext g
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨Φ x,isPlaneExtension_diagonalStabilizerEquiv θ d hd b hb ℝ x,
      isPlaneExtension_diagonalStabilizerEquiv θ d hd b hb Af x⟩
  · rintro ⟨x,hx,hx'⟩
    obtain ⟨y,rfl⟩ := (Φ).surjective x
    exact ⟨_,⟨y,rfl⟩,Prod.ext
      (hx.unique (isPlaneExtension_diagonalStabilizerEquiv θ d hd b hb ℝ y)).symm
      (hx'.unique (isPlaneExtension_diagonalStabilizerEquiv θ d hd b hb Af y)).symm⟩

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
attribute [local instance] diagonalIsometriesOver_locallyCompact planeStabilizer_secondCountable

include hd hb in
theorem hasFinitePlaneStabilizerVolume_of_diagonal
    (hf : HasFiniteHaarDomain (diagonalIsometryDiagonal θ d).range) :
    HasFinitePlaneStabilizerVolume θ (d ∘ some) b := by
  let : IsTopologicalGroup (planeIsometriesOver θ (d ∘ some) ℝ) := pairingIsometryTopologicalGroup ℝ _
  let : IsTopologicalGroup (planeIsometriesOver θ (d ∘ some) Af) := pairingIsometryTopologicalGroup Af _
  exact (hf.map (adelicDiagonalStabilizerEquiv θ d b hd hb)
    (map_diagonalIsometryDiagonal_stabilizer θ d hd b hb)).2

/-- At a nonzero rational level the stabilizer volume reduces to finite
covolume for the diagonal form with one more coefficient, minus the level. -/
theorem hasFinitePlaneStabilizerVolume_of_ne_zero (c : ι → D) (hc : ∀ i, IsUnit (c i))
    (i : rationalLevels θ) (hi : (i : D) ≠ 0) (hu : ∀ x : D, x ≠ 0 → IsUnit x)
    (hf : HasFiniteHaarDomain (diagonalIsometryDiagonal θ
      (fun k : Option ι => k.elim (-(i : D)) c)).range) :
    HasFinitePlaneStabilizerVolume θ c (planeParameter θ i) := by
  let p := fun k : Option ι => k.elim (-(i : D)) c
  have hp : ∀ k, IsUnit (p k)
    | none => hu _ (neg_ne_zero.mpr hi)
    | some j => hc j
  exact hasFinitePlaneStabilizerVolume_of_diagonal θ p hp (planeParameter θ i)
    (neg_eq_iff_eq_neg.mp (planeParameter_level θ i)) hf

end Langlands.Global.WeilSiegel
