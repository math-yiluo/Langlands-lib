import Langlands.Endoscopy.Archimedean.EllipticCharacterExtension

/-! # Coherent choices of induced elliptic representations -/

noncomputable section
open Langlands.RealReductive MeasureTheory

namespace Langlands.Endoscopy.Archimedean

universe d u v w k

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} {B : TwistedSpace G X}
  {ω : G →* ℂ} {n : ℕ}

/-- A unitary identification of the ordinary and twisted actions, with the
specified imaginary twist and phase. -/
def OmegaRepresentation.IsTranslate (π ρ : OmegaRepresentation.{u,v,w} B ω)
    (H : Height B n) (a : Circle) (t : PW.imaginary n) : Prop :=
  ∃ U : π.ordinary.Space ≃ₗᵢ[ℂ] ρ.ordinary.Space,
    (∀ g x, ρ.ordinary.action g (U x) = (H.twist ω t).char g • U (π.ordinary.action g x)) ∧
    ∀ γ x, ρ.op γ (U x) = ((a : ℂ) * (H.twist ω t).factor γ) • U (π.op γ x)

namespace EllipticSection

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P₀ : ParabolicPair R} {I : Type k} {θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra}

/-- Compare each model to the prescribed models on a normalized section. -/
def ExtendsModels (s : EllipticSection.{u,v,w,d,k} P₀ B ω I) (H : Height B n)
    (M : ∀ i, EllipticRealization P₀ θ (s.rep i).val)
    (N : ∀ p : Lifts.{d,u,v,w} P₀ B ω, EllipticRealization P₀ θ p.val) : Prop :=
  ∀ (p : Lifts.{d,u,v,w} P₀ B ω) i (a : Circle) (t : PW.imaginary n),
    p.val.Conjugate (((s.rep i).val.phase a).twist H t) →
    (M i).T.extend.IsTranslate (N p).T.extend H a t

end EllipticSection

/-- Any section of induced models extends uniquely up to equivalence.
The actual operators respect conjugacy, phases and imaginary twists, and
their character rows extend those of the prescribed models. -/
def EllipticOperatorExtensionStatement : Prop :=
  Induction.DiscreteParabolicChangeStatement.{d,u,w} →
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G}, R.IsConnectedRealPoints → R.IsInnerType →
    ∀ {P₀ : ParabolicPair R} {X : Type v} [TopologicalSpace X] {B : TwistedSpace G X}
      {ω : G →* ℂ} {I : Type k} (s : EllipticSection.{u,v,w,d,k} P₀ B ω I)
      (δ : X) (θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra), B.IsTopological → UnitaryCharacter ω →
      (∀ Y, B.ad δ (R.exp Y) = R.exp (θ Y)) →
      (∀ Z ∈ R.lieSplitComponent, θ Z ∈ R.lieSplitComponent) →
      (∃ m : ℕ, 0 < m ∧ ∀ z ∈ Subgroup.center G, (B.ad δ)^[m] z = z) →
      ∀ [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
        {n : ℕ} (H : Height B n), H.SplitCoordinates R →
        ∀ M : ∀ i, EllipticRealization P₀ θ (s.rep i).val,
          (∃ N, s.ExtendsModels H M N) ∧
          ∀ N, s.ExtendsModels H M N →
            (∀ L, s.ExtendsModels H M L →
              ∀ (p q : EllipticSection.Lifts.{d,u,v,w} P₀ B ω) (b : Circle) (u : PW.imaginary n),
              q.val.Conjugate ((p.val.phase b).twist H u) →
              (N p).T.extend.IsTranslate (L q).T.extend H b u) ∧
            ∀ (D : I → PW.Parameter n → OmegaRepresentation.tests R B →ₗ[ℂ] ℂ)
              (F : EllipticSection.Lifts.{d,u,v,w} P₀ B ω → PW.Parameter n →
                OmegaRepresentation.tests R B →ₗ[ℂ] ℂ),
              (∀ i, (M i).IsCharacterFamily dg H (D i)) →
              (∀ p, (N p).IsCharacterFamily dg H (F p)) → s.ExtendsRows θ dg H D F

end Langlands.Endoscopy.Archimedean
