import Langlands.Representation.RealReductive.SmoothInductionTopology
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth

/-! # Smooth Fréchet representation on all normalized sections -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean Function _root_.Topology
open scoped _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual)

local notation "S" => P.normalizedInductionSmooth σ ν
local notation "p₀" => MonoidHom.id G
local notation "hp₀" => isFiniteCentralCover_id G
local notation "K" => R.maximalCompact
local notation "γ" => R.coverOneParameter p₀

local instance : CompactSpace ↥(R.coverMaximalCompact p₀) := inferInstanceAs (CompactSpace ↥K)

open Filter Multiplicative
set_option maxHeartbeats 800000

/-- Right words commute with left translation. -/
theorem rightWord_normalizedInductionTranslation (g : G) (F : S) (w : List ↥R.lieAlgebra)
    (x : G) : iteratedRightDerivative γ w (P.normalizedInductionTranslation σ ν g F).val x =
      iteratedRightDerivative γ w F.val (g⁻¹ * x) := by
  induction w generalizing x with
  | nil => rfl
  | cons X w ih => simp only [iteratedRightDerivative, RealReductive.rightDerivative, ih, mul_assoc]

variable (hσ : σ.IsUnitary)

include hσ in
theorem continuous_smoothInductionTranslation :
    let : TopologicalSpace ↥S := P.smoothInductionTopology σ ν
    Continuous (fun z : G × S => P.normalizedInductionTranslation σ ν z.1 z.2) := by
  intro
  apply (P.continuous_smoothInduction_iff_joint σ ν hσ).mpr
  intro w
  simp only [P.rightWord_normalizedInductionTranslation]
  have h := (P.continuous_smoothInduction_iff_joint σ ν hσ (f := id)).mp continuous_id w
  exact h.comp ((continuous_snd.comp continuous_fst).prodMk
    ((continuous_fst.comp continuous_fst).inv.mul continuous_snd))

/-- Normalized left translations on the full smooth section space. -/
def smoothInductionFrechet : FrechetRepresentation.{v,max v b} G := by
  let : UniformSpace ↥S := P.smoothInductionUniformSpace σ ν
  let : TopologicalSpace ↥S := P.smoothInductionTopology σ ν
  let : IsUniformAddGroup ↥S := P.isUniformAddGroup_smoothInduction σ ν
  let : CompleteSpace ↥S := P.completeSpace_smoothInduction σ ν hσ
  let : FirstCountableTopology ↥S := P.firstCountableTopology_smoothInduction σ ν
  let : T2Space ↥S := P.t2Space_smoothInduction σ ν
  let : ContinuousSMul ℂ ↥S := P.continuousSMul_smoothInduction σ ν
  have hc := P.continuous_smoothInductionTranslation σ ν hσ
  let A : G →* (S →L[ℂ] S) :=
    { toFun := fun g => ⟨P.normalizedInductionTranslation σ ν g,
        hc.comp (continuous_const.prodMk continuous_id)⟩
      map_one' := ContinuousLinearMap.ext fun F => by
        change P.normalizedInductionTranslation σ ν 1 F = F
        rw [map_one]; rfl
      map_mul' := fun g h => ContinuousLinearMap.ext fun F => by
        change P.normalizedInductionTranslation σ ν (g * h) F = _
        rw [map_mul]; rfl }
  refine { Space := ↥S, locallyConvexSpace := ?_, action := A, continuous_action := hc }
  have he : Module.restrictScalars ℝ ℂ ↥S = (inferInstance : Module ℝ ↥S) := by
    refine Module.ext' _ _ fun r F => ?_
    apply Subtype.ext
    funext x
    change (r : ℂ) • F.val x = r • F.val x
    exact Complex.coe_smul _ _
  rw [he]
  exact P.locallyConvexSpace_smoothInduction σ ν

local notation "π" => P.smoothInductionFrechet σ ν hσ

@[simp] theorem smoothInductionFrechet_action (g : G) (F : S) :
    (π).action g F = P.normalizedInductionTranslation σ ν g F := rfl

include hσ in
/-- Compact-finite vectors are dense for the smooth topology. -/
theorem dense_smoothInduction_kFinite :
    let : TopologicalSpace ↥S := P.smoothInductionTopology σ ν
    Dense (kFiniteVectors (P.normalizedInductionTranslation σ ν) K : Set ↥S) := by
  intro
  have hd := topologicalClosure_inf_kFiniteVectors R π ⊤ isClosed_univ fun _ _ _ => trivial
  rw [top_inf_eq] at hd
  change Dense (kFiniteVectors (π).linearRepresentation K : Set (π).Space)
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, hd]
  rfl

include hσ in
/-- Continuous maps out of the normalized sections are determined by compact-finite tests. -/
theorem smoothInduction_ext_of_kFinite {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {L M : S → Y} (hL : Continuous[P.smoothInductionTopology σ ν, inferInstance] L)
    (hM : Continuous[P.smoothInductionTopology σ ν, inferInstance] M)
    (h : ∀ F ∈ kFiniteVectors (P.normalizedInductionTranslation σ ν) K, L F = M F) : L = M := by
  let : TopologicalSpace ↥S := P.smoothInductionTopology σ ν
  funext F
  exact closure_minimal (t := {x | L x = M x}) (fun x hx => h x hx) (isClosed_eq hL hM)
    (P.dense_smoothInduction_kFinite σ ν hσ F)

/-- Infinitesimal translation, including the minus sign from the inverse in the action. -/
def smoothInductionDerivative (X : R.lieAlgebra) (F : S) : S :=
  coverInducedSectionLeftDerivative p₀ P (P.idCoverRep σ) (hp := hp₀) (-X) F

theorem smoothInductionWord_hasDerivAt (X : R.lieAlgebra) (F : S) (w : List ↥R.lieAlgebra) :
    HasDerivAt (fun t : ℝ => P.smoothInductionWord σ ν w
      (P.normalizedInductionTranslation σ ν (R.exp (t • X)) F))
      (P.smoothInductionWord σ ν w (P.smoothInductionDerivative σ ν X F)) 0 := by
  let D (u : List ↥R.lieAlgebra) := iteratedRightDerivative γ u F.val
  obtain ⟨hc, hd⟩ := sectionRightWord_spec p₀ P (P.idCoverRep σ) F
  have hj : Continuous (fun k : K => (k : G)) := continuous_subtype_val
  let W := fun v => coverTranslatedRightWord R p₀ hp₀ D hc hd hj v w
  have h := hasDerivAt_coverTranslatedRightWord R p₀ hp₀ D hc hd hj (-X) [] w 1
  have ha (t : ℝ) : P.smoothInductionWord σ ν w
      (P.normalizedInductionTranslation σ ν (R.exp (t • X)) F) = W [] (1 * γ (-X) (ofAdd t)) := by
    ext k
    change iteratedRightDerivative γ w (P.normalizedInductionTranslation σ ν _ F).val k.val =
      iteratedRightDerivative γ w F.val (1 * γ (-X) (ofAdd t) * k.val)
    rw [P.rightWord_normalizedInductionTranslation, one_mul, RealReductiveGroup.coverOneParameter,
      oneParameterLift_id_apply, smul_neg, R.exp_neg]
  have hb : P.smoothInductionWord σ ν w (P.smoothInductionDerivative σ ν X F) = W [-X] 1 := by
    ext k
    change iteratedRightDerivative γ w (P.smoothInductionDerivative σ ν X F).val k.val =
      iteratedRightDerivative γ (R.adjoint (p₀ k.val⁻¹) (-X) :: w) F.val (1 * k.val)
    rw [one_mul]
    exact iteratedRightDerivative_coverInducedSectionLeftDerivative p₀ P (P.idCoverRep σ)
      (hp := hp₀) (-X) F w k.val
  rw [funext ha, hb]
  exact h

theorem hasLieDerivative_smoothInduction (X : R.lieAlgebra) (F : S) :
    HasLieDerivativeFrechet R π X F (P.smoothInductionDerivative σ ν X F) := by
  let : TopologicalSpace ↥S := P.smoothInductionTopology σ ν
  let J : S →ₗ[ℂ] (List ↥R.lieAlgebra → C(K, σ.Space)) :=
    coverInducedSectionWordMap p₀ P (P.idCoverRep σ) ν
  have hJ : IsInducing J := isInducing_coverInducedSectionWordMap p₀ P (P.idCoverRep σ) ν
  change Tendsto (fun t : ℝ => (↑t⁻¹ : ℂ) •
    (P.normalizedInductionTranslation σ ν (R.exp (t • X)) F - F)) (𝓝[≠] 0)
    (𝓝 (P.smoothInductionDerivative σ ν X F))
  apply hJ.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro w
  have hd := hasDerivAt_iff_tendsto_slope.mp (P.smoothInductionWord_hasDerivAt σ ν X F w)
  refine hd.congr fun t => ?_
  simp only [comp_apply, slope_def_module, sub_zero, zero_smul, RealReductiveGroup.exp_zero,
    map_one, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, Complex.coe_smul]
  rfl

/-- Every smooth section is a smooth vector for the Fréchet representation. -/
theorem smoothVectors_smoothInduction : smoothVectorsFrechet R π = ⊤ := by
  apply top_unique
  apply le_smoothVectorsFrechet
  exact fun F _ X => ⟨_, trivial, P.hasLieDerivative_smoothInduction σ ν hσ X F⟩

end Langlands.RealReductive.ParabolicPair
