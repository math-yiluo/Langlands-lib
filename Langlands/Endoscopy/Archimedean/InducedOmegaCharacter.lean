import Langlands.Endoscopy.Archimedean.OmegaCharacter
import Langlands.Endoscopy.Archimedean.EllipticParameter

/-! # Twisted operators on normalized inductions -/

noncomputable section
open Langlands.RealReductive MeasureTheory

namespace Langlands.Endoscopy.Archimedean

universe u v w d

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]

/-- The operator at a single point of the torsor, with the intertwining
relation of Waldspurger §2.8(1). -/
structure TwistedIntertwiner (B : TwistedSpace G X) (ω : G →* ℂ)
    (ρ : HilbertRepresentation.{u,w} G) (δ : X) where
  op : ρ.Space →L[ℂ] ρ.Space
  invertible : IsUnit op
  intertwines : ∀ g x, ρ.action (B.ad δ g) (op x) = ω g • op (ρ.action g x)

namespace TwistedIntertwiner

variable {B : TwistedSpace G X} {ω : G →* ℂ} {ρ : HilbertRepresentation.{u,w} G}
  {δ : X} (T : TwistedIntertwiner B ω ρ δ)

/-- Extend the point operator by left translation. -/
def extend : OmegaRepresentation.{u,v,w} B ω where
  ordinary := ρ
  op γ := (ρ.action ((B.chart δ).symm γ)).comp T.op
  invertible γ := ((Group.isUnit ((B.chart δ).symm γ)).map ρ.action).mul T.invertible
  left g γ x := by
    obtain ⟨a, rfl⟩ := (B.left_bijective δ).surjective γ
    have e (b : G) : (B.chart δ).symm (B.left b δ) = b := (B.chart δ).symm_apply_apply b
    rw [← B.mul_left, e, e, map_mul]
    rfl
  right γ g x := by
    obtain ⟨a, rfl⟩ := (B.left_bijective δ).surjective γ
    have e (b : G) : (B.chart δ).symm (B.left b δ) = b := (B.chart δ).symm_apply_apply b
    have hg : B.left (B.ad δ g) δ = B.right δ g := (B.chart δ).apply_symm_apply _
    rw [B.commute, ← hg, ← B.mul_left, e, e, map_mul]
    change ρ.action a (ρ.action (B.ad δ g) (T.op x)) = ω g • ρ.action a (T.op (ρ.action g x))
    rw [T.intertwines, map_smul]

theorem extend_apply (g : G) (x : ρ.Space) :
    T.extend.op (B.left g δ) x = ρ.action g (T.op x) := by
  change ρ.action ((B.chart δ).symm (B.chart δ g)) (T.op x) = _
  rw [Equiv.symm_apply_apply]

/-- Circle action on the chosen intertwiner. -/
def phase (a : Circle) : TwistedIntertwiner B ω ρ δ where
  op := (a : ℂ) • T.op
  invertible := T.invertible.smul (Circle.toUnits a)
  intertwines g x := by
    change ρ.action _ ((a : ℂ) • T.op x) = ω g • (a : ℂ) • T.op (ρ.action g x)
    rw [map_smul, T.intertwines, smul_comm]

/-- Conjugation by a bounded automorphism in the commutant changes the
point operator by the scalar `a`. -/
def ConjugatePhase (a : Circle) : Prop :=
  ∃ U : ρ.Space →L[ℂ] ρ.Space, IsUnit U ∧ U ∈ commutingOperators ρ ∧
    ∀ x, U (T.op x) = (a : ℂ) • T.op (U x)

end TwistedIntertwiner

/-- A uniform multiplicity bound and distribution characters for all complex
twists of a normalized induction carrying a twisted intertwiner. -/
def InducedOmegaCharacterStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
    (σ : HilbertRepresentation.{u,w} P.leviSubgroup) (ν : P.ComplexDual),
    σ.IsUnitary → σ.IsIrreducible →
    (∀ Y x, σ.action (P.splitPartExp Y) x = Complex.exp (ν Y) • x) →
    let ρ := P.normalizedInduction (σ.restrictToZeroLevi P) ν
    ∃ C : ℝ, HasKTypeMultiplicityBound R ρ C ∧
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ} {δ : X}
      (T : TwistedIntertwiner B ω ρ δ) {n : ℕ} (H : Height B n) (z : PW.Parameter n),
      HasKTypeMultiplicityBound R (T.extend.modify (H.twist ω z)).ordinary C ∧
      ∃ D : OmegaRepresentation.tests R B →ₗ[ℂ] ℂ,
        OmegaRepresentation.IsTestDistribution R B D ∧
        (∀ (a : Circle) (γ : X) (f : OmegaRepresentation.tests R B),
          ((T.phase a).extend.modify (H.twist ω z)).HasTrace γ μ f.val ((a : ℂ) * D f)) ∧
        ∀ a : Circle, a ≠ 1 → T.ConjugatePhase a → D = 0

end Langlands.Endoscopy.Archimedean
