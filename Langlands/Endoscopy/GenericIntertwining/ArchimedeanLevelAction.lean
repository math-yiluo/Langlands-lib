import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRefinedJacquet
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntegralComparison
import Langlands.Representation.RealReductive.ParabolicRefinementDecomposition

/-! # Determination of the action on Levi sections by compact restrictions -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.Archimedean

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {Q S : ParabolicPair P.zeroLevi} {w : WeylLift Q S}
  {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup} {ν x : Q.ComplexDual} {η y : P.ComplexDual}

private theorem coe_compact (j : P.zeroLevi.maximalCompact) :
    ((j : P.zeroLeviSubgroup) : G) ∈ R.maximalCompact := by
  change (j : P.zeroLeviSubgroup) ∈ R.maximalCompact.subgroupOf P.zeroLeviSubgroup
  rw [← P.zeroLevi_maximalCompact]
  exact j.property

/-- Restriction to a compact translate of the zero Levi preserves compact finiteness. -/
theorem level_kFinite {F : refinedSource σ ν η}
    (hF : F ∈ kFiniteVectors (Ind (P.refinement Q) (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q ν η)) R.maximalCompact) (k : R.maximalCompact) :
    ParabolicPair.levelSection σ ν η k F ∈
      kFiniteVectors (Ind Q σ ν) P.zeroLevi.maximalCompact := by
  have := (mem_kFiniteVectors_iff _ _ _).mp hF
  refine (mem_kFiniteVectors_iff _ _ _).mpr ?_
  let T := ParabolicPair.levelSection σ ν η (k : G)
  let ρ := Ind (P.refinement Q) (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q ν η)
  apply Submodule.finiteDimensional_of_le (S₂ :=
    (Submodule.span ℂ (Set.range fun j : R.maximalCompact => ρ j F)).map T)
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  let a : R.maximalCompact := ⟨_, coe_compact j⟩
  refine ⟨_, Submodule.subset_span ⟨k * a * k⁻¹, rfl⟩, ?_⟩
  apply Subtype.ext
  funext m
  change F.val (((k : G) * ((j : P.zeroLeviSubgroup) : G) * (k : G)⁻¹)⁻¹ * (k * (m : G))) =
    F.val ((k : G) * (((j : P.zeroLeviSubgroup)⁻¹ * m : P.zeroLeviSubgroup) : G))
  rw [Subgroup.coe_mul, Subgroup.coe_inv]
  group

/-- Changing both parameters in the compact picture commutes with restriction
at compact translates. Only the inner parameter changes on the right. -/
theorem level_flat (F : refinedSource σ ν η) (x : Q.ComplexDual) (y : P.ComplexDual)
    (k : R.maximalCompact) :
    ParabolicPair.levelSection σ x y k
      (flatTransport (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q ν η)
        (P.parabolicRefinementParameter Q x y) F) =
      flatTransport σ ν x (ParabolicPair.levelSection σ ν η k F) := by
  apply ext_compact σ x
  intro j
  rw [flatTransport_compact, ParabolicPair.levelSection_apply, ParabolicPair.levelSection_apply]
  exact flatTransport_compact (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q ν η)
    (P.parabolicRefinementParameter Q x y) F ⟨_, R.maximalCompact.mul_mem k.property (coe_compact j)⟩

/-- Identify the output as a refined section with the outer parameter unchanged. -/
def targetSection (w : WeylLift Q S) (σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup)
    (ν : Q.ComplexDual) (η : P.ComplexDual) :
    w.refinedTarget σ ν η →ₗ[ℂ] refinedSource (w.act σ) (w.parameter ν) η where
  toFun H := ⟨H.val, by
    unfold refinedSource
    rw [← w.ambient_parameter ν η]
    exact H.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem targetSection_flat (H : w.refinedTarget σ ν η) (x : Q.ComplexDual) (y : P.ComplexDual) :
    w.targetSection σ x y (flatTransport (w.ambient.act (P.refinementCoefficient Q σ))
      (w.ambient.parameter (P.parabolicRefinementParameter Q ν η))
      (w.ambient.parameter (P.parabolicRefinementParameter Q x y)) H) =
    flatTransport (P.refinementCoefficient S (w.act σ))
      (P.parabolicRefinementParameter S (w.parameter ν) η)
      (P.parabolicRefinementParameter S (w.parameter x) y) (w.targetSection σ ν η H) := by
  apply ext_compact
  intro k
  rw [flatTransport_compact]
  exact flatTransport_compact _ _ _ H k

/-- The inner operator acts on every translate of the zero Levi. -/
def LevelAction (J : w.Operator σ ν) (F : refinedSource σ ν η)
    (H : refinedSource (w.act σ) (w.parameter ν) η) : Prop :=
  ∀ g : G, ParabolicPair.levelSection (w.act σ) (w.parameter ν) η g H =
    J (ParabolicPair.levelSection σ ν η g F)

variable {J : w.Operator σ ν} {F : refinedSource σ ν η}
  {H : refinedSource (w.act σ) (w.parameter ν) η}

/-- Compact translates suffice by covariance of both sections for the same outer exponent. -/
theorem LevelAction.of_compact
    (h : ∀ k : R.maximalCompact, ParabolicPair.levelSection (w.act σ) (w.parameter ν) η k H =
      J (ParabolicPair.levelSection σ ν η k F)) : LevelAction J F H := by
  intro g
  obtain ⟨k, s, rfl⟩ := P.exists_compact_mul_inducing g
  obtain ⟨z, hz, n, hn, he⟩ := P.exists_eq_mul_of_mem_inducingSubgroup s.property
  let l : P.leviSubgroup := ⟨z, hz⟩
  have e : (k : G) * s = (k : G) * P.zeroLeviPart l * P.coverA (MonoidHom.id G) (P.splitCoord l) * n := by
    rw [P.coverA_id, ← P.coe_splitPartExp, mul_assoc (k : G) (P.zeroLeviPart l : G),
      P.zeroLeviPart_mul_splitPartExp, mul_assoc, he]
  rw [e, ParabolicPair.levelSection_mul _ _ _ _ _ _ _ hn,
    ParabolicPair.levelSection_mul _ _ _ _ _ _ _ hn, h k, map_smul]
  exact congrArg (_ • ·) (J.isIntertwining _ _ _ _).symm

/-- Flat transport in the outer exponent preserves the relation even at
noncompact translates, as the two level sections acquire the same scalar. -/
theorem LevelAction.flat (h : LevelAction J F H) (y : P.ComplexDual) :
    LevelAction J (flatTransport (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q ν η)
      (P.parabolicRefinementParameter Q ν y) F)
      (flatTransport (P.refinementCoefficient S (w.act σ))
        (P.parabolicRefinementParameter S (w.parameter ν) η)
        (P.parabolicRefinementParameter S (w.parameter ν) y) H) := by
  intro g
  rw [level_transport, level_transport, h g, map_smul]

open _root_.MeasureTheory

/-- The integral identity in fixed compact pictures, with both exponents free. -/
theorem level_inPicture [MeasurableSpace w.domain] [MeasurableSpace w.ambient.domain]
    {μ : Measure w.domain} {ξ : Measure w.ambient.domain}
    (hm : MeasurePreserving w.quotientEquiv μ ξ)
    {T : w.ambient.Operator (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q ν η)}
    (hJ : w.Realizes μ J) (hT : w.ambient.Realizes ξ T)
    (k : R.maximalCompact) (B : refinedSource σ x y) :
    ParabolicPair.levelSection (w.act σ) (w.parameter x) y k
      (w.targetSection σ x y (inPicture (P.parabolicRefinementParameter Q x y)
        (w.ambient.parameter (P.parabolicRefinementParameter Q x y)) T B)) =
    inPicture x (w.parameter x) J (ParabolicPair.levelSection σ x y k B) := by
  rw [inPicture_apply, targetSection_flat, level_flat, inPicture_apply]
  have h := level_eq hm hJ hT (k : G) (flatTransport (P.refinementCoefficient Q σ)
    (P.parabolicRefinementParameter Q x y) (P.parabolicRefinementParameter Q ν η) B)
  rw [level_flat] at h
  exact congrArg (flatTransport (w.act σ) (w.parameter ν) (w.parameter x)) h

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
