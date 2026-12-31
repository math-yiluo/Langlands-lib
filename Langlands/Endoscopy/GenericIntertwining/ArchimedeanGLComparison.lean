import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPinnedInvolution
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPositionComparison
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalProof

/-! # Full linear flags and the Whittaker equation at the signed Tits lift -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Shimura _root_.MeasureTheory Module
  SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel SmoothModel.Component

universe u v b

namespace SmoothModel

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {R : RealReductiveGroup 𝔸 G} {S : ParabolicPair R} {U : Subgroup G} {χ : U →* ℂˣ}
  {a : ℝˣ} {r : Set (Dual ℝ S.splitPart) → G} {π : HilbertRepresentation.{v,b} S.leviSubgroup}
  {t : S.ComplexDual} {j : CompactLabel S} {A : j.lift.Operator (onZero π) t}

/-- Normalized operator and entire source and target Jacquet families on prescribed cells. -/
structure PinnedComparison (π : HilbertRepresentation.{v,b} S.leviSubgroup) (t : S.ComplexDual)
    (C : ChamberPositions S χ a r) (j : CompactLabel S) (A : j.lift.Operator (onZero π) t) : Prop where
  normalized : PositionedComparison π t a j A
  haar : ∃ μ : Measure U, μ.IsHaarMeasure
  form : ∃ ℓ : π.Space →L[ℂ] ℂ, ‖ℓ‖ = 1
  families : ∀ (μ : Measure U) (hμ : μ.IsHaarMeasure) (ℓ : π.Space →L[ℂ] ℂ), ℓ ≠ 0 →
    ∃ (Ω : ∀ z, Whittaker.functionals U χ (Ind S (onZero π) z))
      (Ωw : ∀ z, Whittaker.functionals U χ (Ind j.pair (j.lift.act (onZero π)) z)),
      EntireJacquet (C.cells μ hμ (baseLabel S)) χ (onZero π) ℓ.toLinearMap Ω ∧
      EntireJacquet (C.cells μ hμ j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ωw ∧
      (∀ z, Ω z ≠ 0) ∧ (∀ z, Ωw z ≠ 0) ∧
      (Ωw (j.lift.parameter t)).val.comp A.toLinearMap = (Ω t).val

theorem PositionedComparison.pinned (p : PositionedComparison π t a j A) (C : ChamberPositions S χ a r) :
    PinnedComparison π t C j A := by
  obtain ⟨μ,hμ⟩ := C.base.exists_haar
  have q := p.at_positions C μ hμ
  obtain ⟨D,d⟩ := q.exists_spectrum
  refine ⟨p,⟨μ,hμ⟩,(q.comparison D d).form,?_⟩
  intro ν hν ℓ hℓ
  obtain ⟨Ω,hΩ,he,_⟩ := ((p.at_positions C ν hν).comparison D d).equations ℓ hℓ
  exact ⟨Ω (baseLabel S),Ω j,(hΩ (baseLabel S)).1,(hΩ j).1,(hΩ (baseLabel S)).2,(hΩ j).2,he⟩

theorem PinnedComparison.at_families {C : ChamberPositions S χ a r} (p : PinnedComparison π t C j A)
    {μ : Measure U} {hμ : μ.IsHaarMeasure} {ℓ : π.Space →L[ℂ] ℂ} (hn : ℓ ≠ 0)
    {Ω : ∀ z, Whittaker.functionals U χ (Ind S (onZero π) z)}
    {Ωw : ∀ z, Whittaker.functionals U χ (Ind j.pair (j.lift.act (onZero π)) z)}
    (h : EntireJacquet (C.cells μ hμ (baseLabel S)) χ (onZero π) ℓ.toLinearMap Ω)
    (hw : EntireJacquet (C.cells μ hμ j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ωw) :
    (Ωw (j.lift.parameter t)).val.comp A.toLinearMap = (Ω t).val := by
  obtain ⟨Φ,Ψ,hΦ,hΨ,_,_,he⟩ := p.families μ hμ ℓ hn
  rwa [h.unique hΦ,hw.unique hΨ]

end SmoothModel

namespace ClassicalForm

variable {n : ℕ} {K : Type} [RCLike K]

private local instance (n : ℕ) (K : Type) [RCLike K] : MeasurableSpace (GeneralLinear n K) := borel _
private local instance (n : ℕ) (K : Type) [RCLike K] : BorelSpace (GeneralLinear n K) := ⟨rfl⟩

namespace FlagPair

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
  (P : FlagPair R completeLabel) (hU : R.toUnits = MonoidHom.id _) (hd : R.dagger = AlgebraInvolution.ofStar)
  {π : HilbertRepresentation.{0,b} P.pair.leviSubgroup} (hi : π.IsIrreducible) (hu : π.IsUnitary)
  {U : Subgroup (GeneralLinear n K)} {χ : U →* ℂˣ} {a : ℝˣ}
  {r : Set (Dual ℝ P.pair.splitPart) → GeneralLinear n K} (C : ChamberPositions P.pair χ a r)

/-- The ordinary and twisted stabilizers on the full diagonal Levi. -/
def Returns (P : FlagPair R completeLabel) (hU : R.toUnits = MonoidHom.id _)
    (hd : R.dagger = AlgebraInvolution.ofStar) (π : HilbertRepresentation.{0,b} P.pair.leviSubgroup)
    (w : WeylLift P.pair P.pair) : Prop :=
  π.IsEquivalent (w.actFull π) ∨ ∃ (σ : K ≃ₐ[ℝ] K) (hσ : Function.Involutive σ),
    π.IsEquivalent (w.actTwisted (LinearPinning.inverseTwist σ hσ P hU hd) π)

theorem pinned_comparison (w : WeylLift P.pair P.pair) (hk : w.rep ∈ R.maximalCompact)
    (he : P.Returns hU hd π w) :
    ∃! A, PinnedComparison π (P.phaseParameter hi hu) C ⟨P.pair,w,hk⟩ A := by
  suffices e : ∃! A, PositionedComparison π (P.phaseParameter hi hu) a ⟨P.pair,w,hk⟩ A by
    obtain ⟨A,p,hA⟩ := e
    exact ⟨A,p.pinned C,fun B q => hA B q.normalized⟩
  rcases he with he | ⟨σ,hσ,he⟩
  · exact P.ordinary_positioned completeLabel_strictMono.injective hi hu C cuspidalJacquetExistence w hk he
  · exact P.twisted_positioned completeLabel_strictMono.injective hi hu C cuspidalJacquetExistence
      (LinearPinning.inverseTwist σ hσ P hU hd) he

end FlagPair

theorem glReal_comparison (a : ℝˣ) (p : Equiv.Perm (Fin n))
    {π : HilbertRepresentation.{0,b} (glRealComplete n).pair.leviSubgroup}
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (he : (glRealComplete n).Returns rfl rfl π (glRealTitsLift (complete_based p))) :
    ∃! A, PinnedComparison π ((glRealComplete n).phaseParameter hi hu) (glReal_positions n a)
      ((glRealDirections n).label p) A :=
  (glRealComplete n).pinned_comparison rfl rfl hi hu (glReal_positions n a)
    ((glRealDirections n).lift p) ((glRealDirections n).compact p) he

theorem glComplex_comparison (a : ℝˣ) (p : Equiv.Perm (Fin n))
    {π : HilbertRepresentation.{0,b} (glComplexComplete n).pair.leviSubgroup}
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (he : (glComplexComplete n).Returns rfl rfl π (glComplexTitsLift (complete_based p))) :
    ∃! A, PinnedComparison π ((glComplexComplete n).phaseParameter hi hu) (glComplex_positions n a)
      ((glComplexDirections n).label p) A :=
  (glComplexComplete n).pinned_comparison rfl rfl hi hu (glComplex_positions n a)
    ((glComplexDirections n).lift p) ((glComplexDirections n).compact p) he

end ClassicalForm
end Langlands.Endoscopy.GenericIntertwining
