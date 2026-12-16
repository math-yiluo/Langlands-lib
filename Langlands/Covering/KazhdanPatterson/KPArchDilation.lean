import Langlands.Covering.KazhdanPatterson.KPArchComplexStar
import Langlands.Covering.KazhdanPatterson.KPArchPolarLift

/-! # Positive central dilation of the archimedean transfers -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open Real Set
variable {𝕜 : Type} [RCLike 𝕜] {E : Type}
local notation "G" => (Matrix (Fin 2) (Fin 2) 𝕜)ˣ

theorem dilate_add (s t : ℝ) (g : G) : dilate (s + t) g = dilate s (dilate t g) := by
  apply Units.ext
  change exp (s + t) • g.val = exp s • exp t • g.val
  rw [exp_add, mul_smul]

theorem distanceParam_dilate (s : ℝ) (g : G) : distanceParam (dilate s g) = distanceParam g := by
  rw [distanceParam, project_dilate, distanceParam]

theorem radialRep_dilate (c s : ℝ) (g : G) :
    radialRep c (dilate s g) = dilate (c * s) (radialRep c g) := by
  rw [radialRep, radius_dilate, log_mul (exp_pos s).ne' (radius_pos g).ne', log_exp,
    distanceParam_dilate, mul_add, dilate_add, radialRep]

/-- Under a positive dilation of degree `n`, the substituted matrix dilates by the
original scalar. The possible weights over the whole positive ray form a finite set. -/
def DilationLaw (n : ℕ) (p point : E → G) (weight : E → ℂ) : Prop :=
  (∀ (y z : E) (s : ℝ), p y = dilate (n * s) (p z) → point y = dilate s (point z)) ∧
    ∀ g : G, {w : ℂ | ∃ y : E, ∃ t : ℝ, p y = dilate t g ∧ weight y = w}.Finite

theorem DilationLaw.along {n : ℕ} {p point : E → G} {weight : E → ℂ}
    (h : DilationLaw n p point weight) {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {y : X → E} (hc : Continuous (weight ∘ y)) (s : X → ℝ) (u : X)
    (hy : ∀ x, p (y x) = dilate (n * s x) (p (y u))) (x : X) :
    weight (y x) = weight (y u) ∧ point (y x) = dilate (s x) (point (y u)) := by
  refine ⟨?_, h.1 _ _ _ (hy x)⟩
  exact isPreconnected_univ.constant_of_mapsTo (h.2 (p (y u))).isDiscrete hc.continuousOn
    (fun t _ => ⟨y t, n * s t, hy t, rfl⟩) (mem_univ x) (mem_univ u)

private theorem substituted_dilate {n : ℕ} (hn : 0 < n) (p : E → G) (y z : E) (s : ℝ)
    (h : p y = dilate (n * s) (p z)) :
    radialRep (n : ℝ)⁻¹ (p y) = dilate s (radialRep (n : ℝ)⁻¹ (p z)) := by
  rw [h, radialRep_dilate, inv_mul_cancel_left₀ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)]

variable [Group E]

theorem complexTransfer_dilation (p : E →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (j : (Matrix (Fin 2) (Fin 2) ℂ)ˣ →* E) (hj : ∀ b, p (j b) = b)
    (χ : p.ker →* ℂ) (hχ : (range χ).Finite) {n : ℕ} (hn : 0 < n) :
    DilationLaw n p (radialRep (n : ℝ)⁻¹ ∘ p) (complexTransfer p j hj χ n (fun _ => 1)) := by
  refine ⟨substituted_dilate hn p, fun g => ?_⟩
  apply (hχ.image (fun z => z * radialTransfer n (fun _ => 1) g)).subset
  rintro _ ⟨y,t,hy,rfl⟩
  refine ⟨χ (splitFactor p j hj y), mem_range_self _, ?_⟩
  simp only [complexTransfer, radialTransfer, hy, distanceParam_dilate]

theorem PolarSection.transfer_dilation [TopologicalSpace E] {p : E →* (Matrix (Fin 2) (Fin 2) ℝ)ˣ}
    (σ : PolarSection p) (χ : p.ker →* ℂ) (hχ : (range χ).Finite) :
    DilationLaw 2 p (radialRep (2 : ℝ)⁻¹ ∘ p) (σ.transfer χ (fun _ => 1)) := by
  refine ⟨by simpa only [Nat.cast_ofNat, Function.comp_apply] using substituted_dilate (n := 2) zero_lt_two p, fun g => ?_⟩
  apply ((hχ.image (fun z => z * halfTransfer (fun _ => 1) g)).insert 0).subset
  rintro _ ⟨y,t,hy,rfl⟩
  rw [PolarSection.transfer]
  split
  · apply mem_insert_of_mem
    refine ⟨χ (σ.factor y), mem_range_self _, ?_⟩
    simp only [halfTransfer, hy, lengthParam, distanceParam_dilate, realTrace, project_dilate]
  · exact mem_insert _ _

end Langlands.KazhdanPatterson.KPArchRadial
