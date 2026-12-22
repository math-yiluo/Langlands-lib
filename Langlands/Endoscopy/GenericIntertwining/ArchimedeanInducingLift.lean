import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMultiplicativity

/-! # Lifting real induced sections along a map on smooth inducing vectors -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean MeasureTheory
open scoped _root_.Topology
open private split_exp radical_decompose from Langlands.Endoscopy.GenericIntertwining.ArchimedeanRefinement

universe u v b d e

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {A : ParabolicPair P.zeroLevi}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup} {α : A.ComplexDual} {x : P.ComplexDual}

/-- The equivariance of the inducing map expressed by evaluation at the identity. -/
structure InducingMap (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup) (α : A.ComplexDual) where
  j : smoothVectorsFrechet P.zeroLevi σ.toFrechet →ₗ[ℂ] A.normalizedInductionSmooth τ α
  eval : ∀ v u m, u.val = σ.action m⁻¹ v.val → (j u).val 1 = (j v).val m

namespace InducingMap

variable (a : InducingMap σ τ α)

/-- Evaluation lands in the smooth vectors, with their algebraic vector space structure. -/
def value (x : P.ComplexDual) (g : G) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) :
    P.normalizedInductionSmooth σ x →ₗ[ℂ] smoothVectorsFrechet P.zeroLevi σ.toFrechet where
  toFun F := ⟨F.val g, smooth_eval F g⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def read (x : P.ComplexDual) (g : G) : P.normalizedInductionSmooth σ x →ₗ[ℂ] τ.Space :=
  (LinearMap.proj (1 : P.zeroLeviSubgroup)).comp
    ((A.normalizedInductionSmooth τ α).subtype.comp (a.j.comp (value x g σ)))

theorem read_mul (F : P.normalizedInductionSmooth σ x) (g : G) (m : P.zeroLeviSubgroup) :
    a.read x (g * (m : G)) F = (a.j (value x g σ F)).val m := by
  exact a.eval (value x g σ F) (value x (g * (m : G)) σ F) m
    (ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth F.property g m m.property)

private theorem read_outer (F : P.normalizedInductionSmooth σ x) (g : G)
    (Y : P.splitPart) (n : G) (hn : n ∈ P.nilradicalSubgroup) :
    a.read x (g * P.coverA (MonoidHom.id G) Y * n) F =
      Complex.exp (-(x Y + (P.rho Y : ℂ))) • a.read x g F := by
  have h : value x (g * P.coverA (MonoidHom.id G) Y * n) σ F =
      Complex.exp (-(x Y + (P.rho Y : ℂ))) • value x g σ F := by
    apply Subtype.ext
    change F.val _ = _ • F.val g
    have he := F.property.2 g 1 Y ⟨n, by rw [P.coverN_id]; exact hn⟩
    simp only [Subgroup.coe_one, mul_one, inv_one, map_one, one_apply_eq_self] at he
    exact he
  change (a.j (value _ _ _ F)).val 1 = _
  rw [h, map_smul]
  rfl

local instance : CompactSpace ↥(R.coverMaximalCompact (MonoidHom.id G)) :=
  inferInstanceAs (CompactSpace ↥R.maximalCompact)

private theorem smooth (hc : Continuous[P.smoothInductionTopology σ x, inferInstance] (a.read x 1))
    (F : P.normalizedInductionSmooth σ x) :
    IsSmoothAlong (R.coverOneParameter (MonoidHom.id G)) (fun g => a.read x g F) := by
  obtain ⟨I, C, _, hb⟩ := exists_coverInducedSectionFiniteBound (MonoidHom.id G) P
    (P.idCoverRep σ) (a.read x 1) hc
  have he : (fun g => a.read x g F) = coverTranslatedSectionEvaluation (MonoidHom.id G) P
      (P.idCoverRep σ) (a.read x 1) F := by
    funext g
    have hv : value x g σ F = value x 1 σ (Ind P σ x g⁻¹ F) := by
      apply Subtype.ext
      change F.val g = F.val ((g⁻¹)⁻¹ * 1)
      rw [inv_inv, mul_one]
    exact congrArg (fun v => (a.j v).val 1) hv
  rw [he]
  exact (coverTranslatedSectionEvaluation_smooth_bound (MonoidHom.id G) P (P.idCoverRep σ)
    (isFiniteCentralCover_id G) (a.read x 1) I hb F).1

private theorem factor (g : G) (m : P.zeroLeviSubgroup) (X : A.splitPart) (Y : P.splitPart)
    (u : radical A) (n : G) :
    g * (m : G) * (P.refinement A).coverA (MonoidHom.id G) (P.refinementSplitEquiv A (X, Y)) *
      (((u : P.zeroLeviSubgroup) : G) * n) =
      g * ((m * A.coverA (MonoidHom.id P.zeroLeviSubgroup) X * (u : P.zeroLeviSubgroup) :
        P.zeroLeviSubgroup) : G) * P.coverA (MonoidHom.id G) Y * n := by
  simp only [split_exp, Subgroup.coe_mul, mul_assoc]
  rw [← mul_assoc (P.coverA _ Y), ← (P.commute_coverA_id u Y).eq, mul_assoc]

set_option maxHeartbeats 500000 in
private theorem mem (hc : Continuous[P.smoothInductionTopology σ x, inferInstance] (a.read x 1))
    (F : P.normalizedInductionSmooth σ x) :
    (fun g => a.read x g F) ∈ WeylLift.refinedSource τ α x := by
  refine ⟨a.smooth hc F, ?_⟩
  intro g m Z n
  obtain ⟨⟨X, Y⟩, rfl⟩ := (P.refinementSplitEquiv A).surjective Z
  obtain ⟨u, r, hr, he⟩ := radical_decompose n.property
  let b := (P.refinementZeroLeviEquiv A).symm ((P.refinement A).coverMIdHom m)
  let m₀ : A.coverM (MonoidHom.id P.zeroLeviSubgroup) := ⟨b.val, b.property⟩
  have hm : (m : G) = ((m₀ : P.zeroLeviSubgroup) : G) := rfl
  dsimp only
  rw [← he, hm, factor, read_outer _ _ _ _ _ hr, read_mul,
    P.parabolicRefinementParameter_apply, P.rho_refinement]
  have h := (a.j (value x g σ F)).property.2 1 m₀ X u
  rw [one_mul] at h
  rw [h, smul_smul, ← Complex.exp_add, Complex.ofReal_add]
  have e : -(x Y + (P.rho Y : ℂ)) + -(α X + (A.rho X : ℂ)) =
      -(α X + x Y + ((A.rho X : ℂ) + P.rho Y)) := by ring
  rw [e]
  rfl

/-- Pointwise evaluation of the inner map gives the refined section. -/
def sectionLift (hc : Continuous[P.smoothInductionTopology σ x, inferInstance] (a.read x 1)) :
    P.normalizedInductionSmooth σ x →ₗ[ℂ] WeylLift.refinedSource τ α x where
  toFun F := ⟨_, a.mem hc F⟩
  map_add' F H := Subtype.ext (funext fun g => map_add (a.read x g) F H)
  map_smul' c F := Subtype.ext (funext fun g => map_smul (a.read x g) c F)

theorem level (hc : Continuous[P.smoothInductionTopology σ x, inferInstance] (a.read x 1))
    (F : P.normalizedInductionSmooth σ x) (g : G) :
    ParabolicPair.levelSection τ α x g (a.sectionLift hc F) = a.j (value x g σ F) :=
  Subtype.ext (funext fun m => a.read_mul F g m)

variable {B : ParabolicPair Q.zeroLevi} {w : WeylLift P Q}
  {υ : HilbertRepresentation.{v,e} B.zeroLeviSubgroup} {β : B.ComplexDual}
  {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
  {ρ : Measure K} {E : τ.Space ≃L[ℂ] υ.Space}
  {ω : Module.Dual ℂ σ.Space} {Λ : Module.Dual ℂ (A.normalizedInductionSmooth τ α)}
  {ω' : Module.Dual ℂ (w.act σ).Space} {Λ' : Module.Dual ℂ (B.normalizedInductionSmooth υ β)}

/-- The two identities on smooth inducing vectors suffice for lifting all source sections. -/
theorem lifts (t : w.InducingTests σ τ υ β E ρ ω' Λ')
    (hc : Continuous[P.smoothInductionTopology σ x, inferInstance] (a.read x 1))
    (hΛ : ∀ v, Λ (a.j v) = ω v.val)
    (ht : ∀ i v, (∫ k, t.t i k ((a.j v).val (w.levi (t.m k))) ∂ρ) = t.L i v.val) :
    t.Lifts x ω Λ := by
  intro F
  refine ⟨a.sectionLift hc F, fun g => ?_, fun i g => ?_⟩
  · rw [level]
    exact hΛ (value x g σ F)
  · refine (integral_congr_ae ?_).trans (ht i (value x g σ F))
    filter_upwards with k
    exact congrArg (t.t i k) (a.read_mul F g (w.levi (t.m k)))

end InducingMap
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
