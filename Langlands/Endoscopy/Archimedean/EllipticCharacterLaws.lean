import Langlands.Endoscopy.Archimedean.EllipticCharacterExtension

/-! # The elliptic Paley–Wiener conditions for distribution characters -/

noncomputable section
open Langlands.RealReductive MeasureTheory
open scoped NNReal

namespace Langlands.Endoscopy.Archimedean

universe d u v w k

namespace EllipticSection

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ}
  {P₀ : ParabolicPair R} {n : ℕ}

/-- The values written in terms of the rows at lifts with trivial split character. -/
def traceValues
    (F : Lifts.{d,u,v,w} P₀ B ω → PW.Parameter n → OmegaRepresentation.tests R B →ₗ[ℂ] ℂ)
    (f : OmegaRepresentation.tests R B) : Values.{u,v,w,d} P₀ B ω n :=
  fun p a t => (a : ℂ) * F ⟨p.val, p.property.1⟩ t.val f

end EllipticSection

/-- An extension gives entire equivariant rows. For their trace values, the
four Paley–Wiener conditions reduce to the uniform bound on the section. -/
def EllipticCharacterLawsStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} {P₀ : ParabolicPair R} {X : Type v} {B : TwistedSpace G X}
    {ω : G →* ℂ} {I : Type k} (s : EllipticSection.{u,v,w,d,k} P₀ B ω I)
    (θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra) [MeasurableSpace G] [BorelSpace G]
    (dg : Measure G) {n : ℕ} (H : Height B n),
    (∀ γ, Continuous (B.ad γ)) → H.SplitCoordinates R →
    ∀ D F, s.ExtendsRows θ dg H D F →
      (∀ p (f : OmegaRepresentation.tests R B), Differentiable ℂ (fun z => F p z f)) ∧
      (∀ (p q : EllipticSection.Lifts.{d,u,v,w} P₀ B ω) (b : Circle) (u : PW.imaginary n),
        q.val.Conjugate ((p.val.phase b).twist H u) →
        ∀ z f, F q z f = (b : ℂ) * F p (u.val + z) f) ∧
      ∀ f : OmegaRepresentation.tests R B,
        (∀ (p : EllipticZero.{u,v,w,d} P₀ B ω) (a : Circle) (t : PW.imaginary n),
          ∃ he : ((p.val.phase a).twist H t).IsElliptic P₀,
            EllipticSection.traceValues F f p a t = F ⟨_, he⟩ 0 f) ∧
        ∀ size : EllipticZero.{u,v,w,d} P₀ B ω → ℝ≥0,
          s.Conditions size H (EllipticSection.traceValues F f) ↔
          ∃ r : PW.Radius, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i z,
            PW.weight r (size (s.rep i)) N z * ‖D i z f‖ ≤ C

end Langlands.Endoscopy.Archimedean
