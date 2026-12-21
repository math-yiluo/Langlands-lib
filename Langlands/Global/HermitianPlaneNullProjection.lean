import Langlands.Global.HermitianDiagonalIsometries
import Langlands.Global.HermitianExtendedLevi

/-! # The diagonal quotient of an isotropic vector stabilizer -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module
namespace Langlands.Global.WeilSiegel

variable {R D ι : Type} [CommRing R] [Ring D] [Algebra R D] [Fintype ι]
    (σ : AlgebraInvolution R D) (c : ι → D) (b : D)
    (hu : ∀ i, IsUnit (c i)) (hb : b = 0)
local notation "W" => (ι → D)
local notation "V" => (W × D × D)
local notation "P" => diagonalPair σ c
local notation "Q" => extendedFramePair σ c
local notation "K" => planeVectorStabilizer σ c b
local notation "U" => pairingIsometries R P
local notation "e₀" => ((0,1,0) : V)
local notation "e₁" => ((0,0,1) : V)

/-- The action on the diagonal summand, with both plane coordinates discarded. -/
def planeNullBlock (g : K) : W →ₗ[R] W :=
  (LinearMap.fst R W (D × D)).comp (g.val.val.toLinearMap.comp (LinearMap.inl R W (D × D)))
local notation "L" => planeNullBlock σ c b

include hb in
theorem planeNull_fix (g : K) : g.val.val e₀ = e₀ := by
  simpa [planeLevelVector,hb] using (show g.val.val (planeLevelVector σ b) =
    planeLevelVector σ b from g.property)

include hb in
theorem planeNull_last (g : K) (x : V) : (g.val.val x).2.2 = x.2.2 := by
  have h := g.val.property e₀ x
  rw [planeNull_fix σ c b hb g] at h
  simpa [extendedFramePair,diagonalPair] using h

include hu hb in
theorem planeNull_first (g : K) (x : V) :
    (g.val.val x).1 = L g x.1 + fun i => (g.val.val e₁).1 i * x.2.2 := by
  have he : x = (x.1,0,0) + planeRight x.2.1 e₀ + planeRight x.2.2 e₁ := by
    ext <;> simp [planeRight]
  conv_lhs => rw [he,map_add,map_add,planeIsometry_right σ c hu,planeIsometry_right σ c hu,
    planeNull_fix σ c b hb g]
  ext; simp [planeRight,planeNullBlock]; rfl

include hu hb in
theorem planeNullBlock_mul (g h : K) (x : W) : L (g*h) x = L g (L h x) := by
  change (g.val.val (h.val.val (x,0,0))).1 = _
  rw [planeNull_first σ c b hu hb,planeNull_last σ c b hb h]
  ext; simp [planeNullBlock]; rfl

/-- The induced action on the orthogonal complement of the isotropic line
modulo that line. -/
def planeNullProjection (hu : ∀ i, IsUnit (c i)) (hb : b = 0) : K →* U where
  toFun g := by
    let e : W ≃ₗ[R] W := {
      toLinearMap := L g
      invFun := L g⁻¹
      left_inv := fun x => by
        change L g⁻¹ (L g x) = x
        rw [← planeNullBlock_mul σ c b hu hb,inv_mul_cancel]; rfl
      right_inv := fun x => by
        change L g (L g⁻¹ x) = x
        rw [← planeNullBlock_mul σ c b hu hb,mul_inv_cancel]; rfl }
    refine ⟨e,fun x y => ?_⟩
    change P (g.val.val (x,0,0)).1 (g.val.val (y,0,0)).1 = P x y
    simpa [extendedFramePair,planeNull_last σ c b hb] using g.val.property (x,0,0) (y,0,0)
  map_one' := by apply Subtype.ext; apply LinearEquiv.ext; intro x; rfl
  map_mul' g h := Subtype.ext (LinearEquiv.ext (planeNullBlock_mul σ c b hu hb g h))

/-- Extend the diagonal isometry by the identity on the hyperbolic plane. -/
def planeNullSection : U →* K where
  toFun g := ⟨⟨g.val.prodCongr (LinearEquiv.refl R (D × D)),fun x y => by
    simp [extendedFramePair]
    exact g.property x.1 y.1⟩,by
      change (g.val 0,(1,-σ b)) = _
      rw [map_zero]; rfl⟩
  map_one' := by apply Subtype.ext; apply Subtype.ext; apply LinearEquiv.ext; intro x; rfl
  map_mul' _ _ := by apply Subtype.ext; apply Subtype.ext; apply LinearEquiv.ext; intro x; rfl

local notation "π₀" => planeNullProjection σ c b hu hb

include hu hb in
theorem planeNullProjection_section (g : U) : π₀ (planeNullSection σ c b g) = g := by
  apply Subtype.ext; apply LinearEquiv.ext; intro x; rfl

/-- The column opposite to the fixed vector has prescribed self-pairing. -/
theorem planeNull_column (hb : b = 0) (g : K) :
    P (g.val.val e₁).1 (g.val.val e₁).1 + ((g.val.val e₁).2.1 + σ (g.val.val e₁).2.1) = 0 := by
  have h := g.val.property e₁ e₁
  simp only [extendedFramePair,planeNull_last σ c b hb,mul_one,map_zero,zero_add] at h
  rw [add_comm (g.val.val e₁).2.1]
  simpa [diagonalPair] using h

include hu hb in
/-- The block and the opposite column determine the isometry. -/
theorem planeNull_ext {g h : K} (hp : π₀ g = π₀ h) (he : g.val.val e₁ = h.val.val e₁) : g = h := by
  apply Subtype.ext; apply Subtype.ext; apply LinearEquiv.ext
  intro x
  have hf : (g.val.val x).1 = (h.val.val x).1 := by
    have hh : L g x.1 = L h x.1 := congrArg (fun t : U => t.val x.1) hp
    rw [planeNull_first σ c b hu hb,planeNull_first σ c b hu hb h,hh,he]
  have hl := (planeNull_last σ c b hb g x).trans (planeNull_last σ c b hb h x).symm
  refine Prod.ext hf (Prod.ext ?_ hl)
  have ht := (g.val.property e₁ x).trans (h.val.property e₁ x).symm
  rw [he] at ht
  simpa [extendedFramePair,hf,hl,planeNull_last σ c b hb h] using ht

variable (hc : ∀ i, σ (c i) = c i)
/-- A shear fixing the first isotropic vector. -/
def planeNullShear (hb : b = 0) (hc : ∀ i, σ (c i) = c i) (p : W) (r : D)
    (hr : P p p + (r + σ r) = 0) : K :=
  ⟨planeSwap σ c * planeShear σ c hc p r hr * planeSwap σ c,by
    change (planeSwap σ c * planeShear σ c hc p r hr * planeSwap σ c).val
      (planeLevelVector σ b) = planeLevelVector σ b
    rw [show planeLevelVector σ b = e₀ by simp [planeLevelVector,hb]]
    change ((0 : W) + fun i => p i * 0, (1:D) - P p 0 + r * 0, (0:D)) = e₀
    simp [diagonalPair,Pi.zero_def]⟩

local notation "n₀" => planeNullShear σ c b hb hc

theorem planeNullShear_apply (p : W) (r : D) (hr : P p p + (r + σ r) = 0) (x : V) :
    (n₀ p r hr).val.val x =
      (x.1 + fun i => p i * x.2.2,x.2.1 - P p x.1 + r * x.2.2,x.2.2) := rfl

theorem planeNullShear_column (p : W) (r : D) (hr : P p p + (r + σ r) = 0) :
    (n₀ p r hr).val.val e₁ = (p,r,1) := by
  rw [planeNullShear_apply]
  simp [diagonalPair]

theorem planeNullProjection_shear (p : W) (r : D) (hr : P p p + (r + σ r) = 0) :
    π₀ (n₀ p r hr) = 1 := by
  apply Subtype.ext; apply LinearEquiv.ext; intro x
  change ((n₀ p r hr).val.val (x,0,0)).1 = x
  rw [planeNullShear_apply]
  ext; simp

section Topology
variable [TopologicalSpace R] [IsTopologicalRing R] [Module.Free R D] [Module.Finite R D]

theorem continuous_planeNullProjection : Continuous (π₀) := by
  let : TopologicalSpace D := moduleTopology R D
  let : IsModuleTopology R D := ⟨rfl⟩
  let : ContinuousAdd D := IsModuleTopology.toContinuousAdd R D
  apply continuous_pairingIsometry_hom R _ (π₀)
  intro x
  exact ((continuous_pairingIsometry_eval R Q (x,0,0)).comp continuous_subtype_val).fst

theorem continuous_planeNullSection : Continuous (planeNullSection σ c b) := by
  let : TopologicalSpace D := moduleTopology R D
  let : IsModuleTopology R D := ⟨rfl⟩
  let : ContinuousAdd D := IsModuleTopology.toContinuousAdd R D
  apply continuous_induced_rng.mpr
  apply continuous_pairingIsometry_hom R Q ((K).subtype.comp (planeNullSection σ c b))
  intro x
  exact (continuous_pairingIsometry_eval R P x.1).prodMk continuous_const
end Topology

end Langlands.Global.WeilSiegel
