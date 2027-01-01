import Langlands.Endoscopy.GenericIntertwining.ArchimedeanUpperWhittaker
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLComparison

/-! # A single upper Jacquet cell on both sides of the linear comparison -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura Langlands.HarmonicAnalysis _root_.MeasureTheory
  SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel SmoothModel.Component
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors

universe b

section
variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {R : RealReductiveGroup 𝔸 G} {S : ParabolicPair R} {U : Subgroup G} {χ : U →* ℂˣ}
  {a : ℝˣ} {r : Set (Module.Dual ℝ S.splitPart) → G} {π : HilbertRepresentation.{0,b} S.leviSubgroup}
  {t : S.ComplexDual} {j : CompactLabel S} {A : j.lift.Operator (onZero π) t}
  {C : ChamberPositions S χ a r}

private theorem common_cell (q : PinnedComparison π t C j A) (μ : Measure U) (hμ : μ.IsHaarMeasure)
    (c : JacquetCell U) (e : C.cells μ hμ (baseLabel S) = c) (ew : C.cells μ hμ j = c)
    (ℓ : π.Space →L[ℂ] ℂ) (hn : ℓ ≠ 0) :
    ∃ (Ω : ∀ z, Whittaker.functionals U χ (Ind S (onZero π) z))
      (Ωw : ∀ z, Whittaker.functionals U χ (Ind j.pair (j.lift.act (onZero π)) z)),
      EntireJacquet c χ (onZero π) ℓ.toLinearMap Ω ∧
      EntireJacquet c χ (j.lift.act (onZero π)) ℓ.toLinearMap Ωw ∧
      (∀ z, Ω z ≠ 0) ∧ (∀ z, Ωw z ≠ 0) ∧
      (Ωw (j.lift.parameter t)).val.comp A.toLinearMap = (Ω t).val := by
  obtain ⟨Ω,Ωw,h,hw,f⟩ := q.families μ hμ ℓ hn
  exact ⟨Ω,Ωw,e ▸ h,ew ▸ hw,f⟩

end

variable {n : ℕ} {K : Type} [RCLike K]

private local instance (n : ℕ) (K : Type) [RCLike K] : MeasurableSpace (GeneralLinear n K) := borel _
private local instance (n : ℕ) (K : Type) [RCLike K] : BorelSpace (GeneralLinear n K) := ⟨rfl⟩

namespace FlagPair

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
  (P : FlagPair R completeLabel) (hU : R.toUnits = MonoidHom.id _)
  (ψ : UnitaryAdditiveCharacter K)
  (μ : Measure P.pair.nilradicalSubgroup) (hμ : μ.IsHaarMeasure)

/-- The full upper unipotent with its specified Haar measure at the signed longest lift. -/
def upperCell (hU : R.toUnits = MonoidHom.id _) (μ : Measure P.pair.nilradicalSubgroup)
    (hμ : μ.IsHaarMeasure) : JacquetCell P.pair.nilradicalSubgroup where
  opp := P.pair.oppositePair.nilradicalSubgroup
  long := longLift n K
  domain := P.pair.nilradicalSubgroup
  mem_domain x := by rw [← P.long_transports hU]; simp [mul_assoc]
  le := le_rfl
  μ := μ
  haar := hμ

theorem upperCell_integrand {σ : HilbertRepresentation.{0,b} P.pair.zeroLeviSubgroup}
    (ℓ : Module.Dual ℂ σ.Space) {z : P.pair.ComplexDual}
    (F : P.pair.normalizedInductionSmooth σ z) (u : P.pair.nilradicalSubgroup) :
    integrand (P.upperCell hU μ hμ) (P.upperCharacter hU ψ) ℓ F u =
      ℓ (F.val (((longLift n K)⁻¹ * u.val)⁻¹)) *
        (ψ.complex (∑ s : {ij : Fin n × Fin n // ij.1.val + 1 = ij.2.val},
          u.val.val s.val.1 s.val.2))⁻¹ := by
  change ℓ (F.val (u.val⁻¹ * longLift n K)) * (P.upperCharacter hU ψ u : ℂ)⁻¹ = _
  rw [P.upperCharacter_apply,mul_inv_rev,inv_inv]

variable (T : LinearDirections P.pair n) {a : ℝˣ}
  (C : ChamberPositions P.pair (P.upperCharacter hU ψ) a
    (fun d => longLift n K * T.representatives 1 d))
  (p : Equiv.Perm (Fin n))

theorem cell_at_permutation :
    C.cells μ hμ (T.label p) = P.upperCell hU μ hμ := by
  unfold ChamberPositions.cells GenericPosition.full upperCell
  congr 1
  rw [longAt,mul_assoc]
  change longLift n K * longAt (T.representatives 1) (T.label p) = _
  rw [T.longAt_label,mul_one]

variable {π : HilbertRepresentation.{0,b} P.pair.leviSubgroup} {t : P.pair.ComplexDual}
  {A : (T.label p).lift.Operator (onZero π) t}

/-- The operator is normalized at the given scale. Both entire Jacquet families
use the same full upper cell, including its measure and its longest representative. -/
structure UpperComparison (P : FlagPair R completeLabel) (hU : R.toUnits = MonoidHom.id _)
    (ψ : UnitaryAdditiveCharacter K) (a : ℝˣ) (T : LinearDirections P.pair n)
    (p : Equiv.Perm (Fin n)) (π : HilbertRepresentation.{0,b} P.pair.leviSubgroup)
    (t : P.pair.ComplexDual) (A : (T.label p).lift.Operator (onZero π) t) : Prop where
  normalized : PositionedComparison π t a (T.label p) A
  haar : ∃ μ : Measure P.pair.nilradicalSubgroup, μ.IsHaarMeasure
  form : ∃ ℓ : π.Space →L[ℂ] ℂ, ‖ℓ‖ = 1
  families : ∀ (μ : Measure P.pair.nilradicalSubgroup) (hμ : μ.IsHaarMeasure)
    (ℓ : π.Space →L[ℂ] ℂ), ℓ ≠ 0 →
    ∃ (Ω : ∀ z, Whittaker.functionals _ (P.upperCharacter hU ψ) (Ind P.pair (onZero π) z))
      (Ωw : ∀ z, Whittaker.functionals _ (P.upperCharacter hU ψ)
        (Ind (T.label p).pair ((T.label p).lift.act (onZero π)) z)),
      EntireJacquet (P.upperCell hU μ hμ) (P.upperCharacter hU ψ) (onZero π) ℓ.toLinearMap Ω ∧
      EntireJacquet (P.upperCell hU μ hμ) (P.upperCharacter hU ψ)
        ((T.label p).lift.act (onZero π)) ℓ.toLinearMap Ωw ∧
      (∀ z, Ω z ≠ 0) ∧ (∀ z, Ωw z ≠ 0) ∧
      (Ωw ((T.label p).lift.parameter t)).val.comp A.toLinearMap = (Ω t).val

theorem upper_of_pinned (q : PinnedComparison π t C (T.label p) A) :
    P.UpperComparison hU ψ a T p π t A := by
  refine ⟨q.normalized,q.haar,q.form,?_⟩
  intro ν hν
  refine common_cell q ν hν (P.upperCell hU ν hν) ?_ (P.cell_at_permutation hU ψ ν hν T C p)
  rw [← T.at_one,P.cell_at_permutation]

set_option maxHeartbeats 800000 in
theorem UpperComparison.equation {P : FlagPair R completeLabel} {hU : R.toUnits = MonoidHom.id _}
    {ψ : UnitaryAdditiveCharacter K} {T : LinearDirections P.pair n} {p : Equiv.Perm (Fin n)}
    {π : HilbertRepresentation.{0,b} P.pair.leviSubgroup} {t : P.pair.ComplexDual}
    {A : (T.lift p).Operator (onZero π) t} (q : P.UpperComparison hU ψ a T p π t A)
    {μ : Measure P.pair.nilradicalSubgroup} {hμ : μ.IsHaarMeasure}
    {ℓ : π.Space →L[ℂ] ℂ} (hn : ℓ ≠ 0)
    {Ω : ∀ z, Whittaker.functionals _ (P.upperCharacter hU ψ) (Ind P.pair (onZero π) z)}
    {Ωw : ∀ z, Whittaker.functionals _ (P.upperCharacter hU ψ)
      (Ind P.pair ((T.lift p).act (onZero π)) z)}
    (h : EntireJacquet (P.upperCell hU μ hμ) (P.upperCharacter hU ψ) (onZero π) ℓ.toLinearMap Ω)
    (hw : EntireJacquet (P.upperCell hU μ hμ) (P.upperCharacter hU ψ)
      ((T.lift p).act (onZero π)) ℓ.toLinearMap Ωw) :
    (Ωw ((T.lift p).parameter t)).val.comp A.toLinearMap = (Ω t).val := by
  obtain ⟨Φ,Ψ,hΦ,hΨ,_,_,he⟩ := q.families μ hμ ℓ hn
  rwa [h.unique hΦ,hw.unique hΨ]

include C in
theorem upper_comparison (hd : R.dagger = AlgebraInvolution.ofStar)
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (he : P.Returns hU hd π (T.lift p)) :
    ∃! A, P.UpperComparison hU ψ a T p π (P.phaseParameter hi hu) A := by
  obtain ⟨A,q,hA⟩ := P.pinned_comparison hU hd hi hu C (T.lift p) (T.compact p) he
  exact ⟨A,P.upper_of_pinned hU ψ T C p q,fun B hB => hA B (hB.normalized.pinned C)⟩

end FlagPair

theorem glReal_upperComparison (a : ℝˣ) (p : Equiv.Perm (Fin n))
    {π : HilbertRepresentation.{0,b} (glRealComplete n).pair.leviSubgroup}
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (he : (glRealComplete n).Returns rfl rfl π (glRealTitsLift (complete_based p))) :
    ∃! A, (glRealComplete n).UpperComparison rfl (realScaledCharacter a) a
      (glRealDirections n) p π ((glRealComplete n).phaseParameter hi hu) A :=
  (glRealComplete n).upper_comparison rfl _ (glRealDirections n) (glReal_upperPositions n a)
    p rfl hi hu he

theorem glComplex_upperComparison (a : ℝˣ) (p : Equiv.Perm (Fin n))
    {π : HilbertRepresentation.{0,b} (glComplexComplete n).pair.leviSubgroup}
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (he : (glComplexComplete n).Returns rfl rfl π (glComplexTitsLift (complete_based p))) :
    ∃! A, (glComplexComplete n).UpperComparison rfl (complexScaledCharacter (realToComplex a)) a
      (glComplexDirections n) p π ((glComplexComplete n).phaseParameter hi hu) A :=
  (glComplexComplete n).upper_comparison rfl _ (glComplexDirections n) (glComplex_upperPositions n a)
    p rfl hi hu he

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
