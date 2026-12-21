import Langlands.Global.HermitianPlaneNullProjection

/-! # Continuous parameters of the shear subgroup -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module
open scoped TensorProduct Classical
namespace Langlands.Global.WeilSiegel

section Eval
variable (R : Type) {X D Y : Type} [CommRing R] [AddCommGroup X] [Module R X]
    [TopologicalSpace R] [IsTopologicalRing R] [Module.Finite R X] [Module.Free R X]
    [TopologicalSpace X] [IsModuleTopology R X] [TopologicalSpace Y]
local notation "E" => Module.End R X
private local instance : TopologicalSpace E := moduleTopology R E
private local instance : IsModuleTopology R E := ⟨rfl⟩
private local instance : IsTopologicalRing E := IsModuleTopology.isTopologicalRing R E

private theorem continuous_end_eval_family (f : Y → E) (h : ∀ x, Continuous fun y => f y x) :
    Continuous f := by
  let : ContinuousAdd X := IsModuleTopology.toContinuousAdd R X
  let b := Free.chooseBasis R X
  let e := b.constr (M' := X) R
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hf : (fun y => e (fun i => f y (b i))) = f := by
    funext y
    apply b.ext
    intro i
    exact b.constr_basis R _ i
  rw [← hf]
  exact he.comp (continuous_pi fun i => h (b i))

/-- A family of isometries is continuous if all evaluations in both directions are. -/
theorem continuous_pairingIsometry_family (P : X → X → D) (f : Y → pairingIsometries R P)
    (h : ∀ x, Continuous fun y => (f y).val x)
    (h' : ∀ x, Continuous fun y => (f y).val.symm x) : Continuous f := by
  apply (isEmbedding_pairingIsometryGL R P).continuous_iff.mpr
  apply Units.continuous_iff.mpr
  exact ⟨continuous_end_eval_family R _ h,continuous_end_eval_family R _ h'⟩
end Eval

section Scalar
variable {R D ι : Type} [CommRing R] [Ring D] [Algebra R D] [Fintype ι]
    (σ : AlgebraInvolution R D) (c : ι → D) (b : D) (hb : b = 0)
    (hc : ∀ i, σ (c i) = c i) (t : R) (ht : t + t = 1)
local notation "W" => (ι → D)
local notation "V" => (W × D × D)
local notation "P" => diagonalPair σ c
local notation "K" => planeVectorStabilizer σ c b
local notation "e₁" => ((0,0,1) : V)

/-- Replace the symmetric part of an arbitrary parameter by the value
required by the column equation. -/
def planeNullEntry (p : W) (q : D) : D := t • (q - σ q - P p p)
local notation "r₀" => planeNullEntry σ c t

include hc ht in
theorem planeNullEntry_trace (p : W) (q : D) : P p p + (r₀ p q + σ (r₀ p q)) = 0 := by
  rw [planeNullEntry,σ.apply_smul,map_sub,map_sub,σ.apply_apply,diagonalPair_swap σ c hc,
    ← smul_add,show (q - σ q - P p p) + (σ q - q - P p p) = -(P p p + P p p) by abel,
    smul_neg,smul_add,← add_smul,ht,one_smul,add_neg_cancel]

include ht in
theorem planeNullEntry_add (p : W) (r z : D) (hr : P p p + (r + σ r) = 0) :
    r₀ p (r+z) = r + r₀ 0 z := by
  have he : P (0 : W) 0 = 0 := by simp [diagonalPair]
  rw [planeNullEntry,planeNullEntry,he,sub_zero,map_add,eq_neg_of_add_eq_zero_left hr,
    show r + z - (σ r + σ z) - -(r + σ r) = r + r + (z - σ z) by abel,
    smul_add,smul_add,← add_smul,ht,one_smul]

/-- A shear with unrestricted parameters in the vector space and algebra. -/
def planeNullParam (hb : b = 0) (hc : ∀ i, σ (c i) = c i) (ht : t+t=1) (p : W) (q : D) : K :=
  planeNullShear σ c b hb hc p (r₀ p q) (planeNullEntry_trace σ c hc t ht p q)
local notation "n₀" => planeNullParam σ c b t hb hc ht

theorem planeNullParam_apply (p : W) (q : D) (x : V) :
    (n₀ p q).val.val x =
      (x.1 + fun i => p i * x.2.2,x.2.1 - P p x.1 + r₀ p q * x.2.2,x.2.2) := rfl

theorem planeNullParam_symm (p : W) (q : D) (x : V) :
    (n₀ p q).val.val.symm x =
      (x.1 - fun i => p i * x.2.2,x.2.1 - r₀ p q * x.2.2 + P p (x.1 - fun i => p i * x.2.2),
        x.2.2) := rfl

/-- The first block of the opposite column changes by plain addition. -/
theorem planeNullParam_first (p : W) (q : D) (g : K) :
    ((n₀ p q * g).val.val e₁).1 = (g.val.val e₁).1 + p := by
  change ((n₀ p q).val.val (g.val.val e₁)).1 = _
  rw [planeNullParam_apply,planeNull_last σ c b hb g]
  simp

variable (hu : ∀ i, IsUnit (c i))
local notation "π₀" => planeNullProjection σ c b hu hb

theorem planeNullProjection_param (p : W) (q : D) : π₀ (n₀ p q) = 1 :=
  planeNullProjection_shear σ c b hu hb hc p _ _

/-- A central shear adds its parameter before enforcing the column equation. -/
theorem planeNullParam_central (g : K) (hg : π₀ g = 1) (z : D) :
    n₀ 0 z * g = n₀ (g.val.val e₁).1 ((g.val.val e₁).2.1 + z) := by
  apply planeNull_ext σ c b hu hb
  · rw [map_mul,planeNullProjection_param,hg,one_mul,planeNullProjection_param]
  · change (n₀ 0 z).val.val (g.val.val e₁) = _
    rw [planeNullParam_apply,planeNullParam,planeNullShear_column,
      planeNullEntry_add σ c t ht _ _ z (planeNull_column σ c b hb g),planeNull_last σ c b hb g]
    ext <;> simp [diagonalPair]

variable [TopologicalSpace R] [IsTopologicalRing R] [Module.Free R D] [Module.Finite R D]
    [TopologicalSpace D] [IsModuleTopology R D] [IsTopologicalRing D]

theorem continuous_planeNullParam : Continuous fun x : W × D => n₀ x.1 x.2 := by
  have hP : Continuous (Function.uncurry (P)) :=
    IsModuleTopology.continuous_bilinear_of_finite_left (diagonalBilinear σ c)
  have hσ : Continuous σ.linear := IsModuleTopology.continuous_of_linearMap σ.linear
  have ht' : Continuous fun x : W × D => r₀ x.1 x.2 := by
    unfold planeNullEntry
    exact (continuous_snd.sub (hσ.comp continuous_snd) |>.sub
      (hP.comp (continuous_fst.prodMk continuous_fst))).const_smul t
  apply continuous_induced_rng.mpr
  apply continuous_pairingIsometry_family R (extendedFramePair σ c)
  · intro y
    change Continuous fun x : W × D => (n₀ x.1 x.2).val.val y
    simp only [planeNullParam_apply]
    have : Continuous fun x : W × D => P x.1 y.1 := hP.comp (continuous_fst.prodMk continuous_const)
    fun_prop
  · intro y
    change Continuous fun x : W × D => (n₀ x.1 x.2).val.val.symm y
    simp only [planeNullParam_symm]
    have : Continuous fun x : W × D => P x.1 (y.1 - fun i => x.1 i * y.2.2) :=
      hP.comp (continuous_fst.prodMk (by fun_prop))
    fun_prop
end Scalar

end Langlands.Global.WeilSiegel
