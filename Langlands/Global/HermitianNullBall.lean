import Langlands.Global.HermitianBallProducts
import Langlands.Global.HermitianNullTopology
import Langlands.Global.OrbitProductChart

/-! # Neighborhood coverage for the null frame product -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
open Langlands.Shimura Module

namespace Langlands.Global.WeilSiegel
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    (τ : AlgebraInvolution ℝ A) (a : A) (ha : τ a = a)
local notation "X" => (A × A × A)
local notation "U" => frameUnitary τ a
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (w : S →L[ℝ] A) (hw : ∀ z, τ (w z) = - w z)
    (u : S → frameLineGroup τ a)
local notation "E" => (S × A × A)
local notation "K" => (S × A × S)
local notation "Z" => (K × E)
open Filter
open scoped _root_.Topology

private local instance : TopologicalSpace (Module.End ℝ X) := moduleTopology ℝ _
private local instance : IsModuleTopology ℝ (Module.End ℝ X) := ⟨rfl⟩
local notation "N" => frameNullGroup τ a
local notation "L" => frameLineGroup τ a
local notation "k" => frameNullParameters τ a ha w hw u
local notation "f" => frameNullSection τ a ha w hw

/-- The null parameters regarded as a family in the stabilizer. -/
def frameNullBall (z : K) : N := ⟨k z,frameNullParameters_fixed τ a ha w hw u z⟩

local notation "d" => frameNullBall τ a ha w hw u
variable (h : IsUnit a) [IsModuleTopology ℝ A]
local notation "C" => frameNullHomeomorph τ a h ha (2:ℝ)⁻¹ (by norm_num)

set_option maxHeartbeats 600000 in
/-- In the stabilizer homeomorphism the parameters separate as line, shift and skew. -/
theorem frameNullBall_coordinates (z : K) :
    C (d z) = (u z.1,z.2.1,⟨w z.2.2,hw z.2.2⟩) := by
  have he (x y b : A) : (d z).val.val (x,y,b) =
      (frameBallRadical τ a ha z.2.1 (w z.2.2) (hw z.2.2)).val
        ((u z.1).val.val*x,y,b) := rfl
  have hp : frameNullShift τ a (d z) = z.2.1 := by
    unfold frameNullShift
    rw [he,frameBallRadical_apply]
    simp
  refine Prod.ext ?_ (Prod.ext hp (Subtype.ext ?_))
  · change frameNullLine τ a h (d z) = u z.1
    apply Subtype.ext
    apply Units.ext
    rw [frameNullLine_val,he,frameBallRadical_apply]
    simp
  · change frameNullMiddle τ a (d z) + (2:ℝ)⁻¹ •
      (τ (frameNullShift τ a (d z)) * a * frameNullShift τ a (d z)) = w z.2.2
    unfold frameNullMiddle
    rw [hp,he,frameBallRadical_apply]
    simp

variable [FiniteDimensional ℝ S] {u} {l : S →L[ℝ] A}

include h in
set_option maxHeartbeats 700000 in
/-- Relative coverage of the stabilizer follows from coverage of the line. -/
theorem frameNullBall_nhds (e : S ≃ₗ[ℝ] frameSkew τ) (he : ∀ z, w z = (e z : A))
    (hu : IsFrameLineVariation τ a u l) (hn : map u (𝓝 0) = 𝓝 1) :
    map (fun z => (k z)⁻¹) (𝓝 0) = 𝓝[(N : Set U)] (1 : U) := by
  have h₀ : d 0 = 1 := Subtype.ext (hasFrameVariation_nullParameters τ a ha w hw hu).one
  have hp : C ∘ d = Prod.map u (Prod.map id e) := by
    funext z
    rw [Function.comp_apply,frameNullBall_coordinates]
    exact Prod.ext rfl (Prod.ext rfl (Subtype.ext (he _)))
  have he' : map e (𝓝 0) = 𝓝 0 := by
    have hr : map e (𝓝 0) = 𝓝 (e 0) := e.toContinuousLinearEquiv.toHomeomorph.map_nhds_eq 0
    rwa [map_zero] at hr
  have hq : map (C ∘ d) (𝓝 0) = 𝓝 (C 1) := by
    rw [← h₀]
    change _ = 𝓝 ((C ∘ d) 0)
    rw [hp]
    change map (Prod.map u (Prod.map id e)) (𝓝 ((0 : S),(0 : A),(0 : S))) =
      𝓝 (u 0,(0 : A),e 0)
    rw [nhds_prod_eq,nhds_prod_eq,← prod_map_map_eq',← prod_map_map_eq',hn,map_id,
      he',hu.1,map_zero,nhds_prod_eq,nhds_prod_eq]
  have hq' : map d (𝓝 0) = 𝓝 1 := by
    have hr := congrArg (map (C).symm) hq
    rw [map_map,(C).symm.map_nhds_eq,(C).symm_apply_apply] at hr
    simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using hr
  have hi : map (fun g : N => g⁻¹) (𝓝 1) = 𝓝 1 := by
    simpa using (Homeomorph.inv N).map_nhds_eq (1 : N)
  have hs := map_nhds_subtype_val (s := (N : Set U)) (1 : N)
  rw [← hi,← hq',map_map,map_map] at hs
  exact hs

variable (t : frameUnitary τ a)
local notation "R" => frameBallProduct τ a t

include h in
set_option maxHeartbeats 800000 in
/-- Relative coverage of the null orbit and of the line suffices for coverage
of the full null product. -/
theorem frameNullProduct_nhds (e : S ≃ₗ[ℝ] frameSkew τ) (he : ∀ z, w z = (e z : A))
    (hu : IsFrameLineVariation τ a u l) (hn : map u (𝓝 0) = 𝓝 1)
    {Y : Set X} (hy : ∀ g : U, g.val (0,1,0) ∈ Y)
    (ho : map (fun z => (t * f z).val (0,1,0)) (𝓝 0) = 𝓝[Y] ((t * f 0).val (0,1,0))) :
    map (R f k) (𝓝 0) = 𝓝 (R f k 0) := by
  let p : U → X := fun g => (g⁻¹).val (0,1,0)
  let b : E → U := fun z => (t * f z)⁻¹
  have hp : p ∘ b = fun z => (t * f z).val (0,1,0) := by
    funext z
    simp only [Function.comp_apply,p,b,inv_inv]
  have hq : map p (𝓝 (b 0)) ≤ map (p ∘ b) (𝓝 0) := by
    rw [hp,ho]
    have heq : (t * f 0).val (0,1,0) = p (b 0) := (congrFun hp 0).symm
    rw [heq]
    exact tendsto_nhdsWithin_iff.mpr ⟨(continuous_frameUnitary_eval_inv τ a
      (0,1,0)).continuousAt,Eventually.of_forall fun g => hy g⁻¹⟩
  have hc : ContinuousAt b 0 :=
    (continuousAt_const.mul (hasFrameVariation_nullSection τ a ha w hw).continuousAt).inv
  have hk := frameNullBall_nhds τ a ha w hw h e he hu hn
  have h₀ : (k 0)⁻¹ = 1 := by
    rw [(hasFrameVariation_nullParameters τ a ha w hw hu).one,inv_one]
  have hr : R f k 0 = b 0 := by
    change (k 0)⁻¹ * b 0 = _
    rw [h₀,one_mul]
  rw [hr]
  refine map_nhds_orbitProduct (p := p) ?_ hc hq hk h₀
  intro g g' heq
  change g.val (p g') = (0,1,0)
  rw [← heq]
  exact g.val.apply_symm_apply _

end Langlands.Global.WeilSiegel
