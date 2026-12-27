import Langlands.Stabilization.Local.WeightedPadic.TemperedOmega
import Langlands.Stabilization.Local.WeightedPadic.WeightedCharacter

/-! # Normalized induction in the twisted rational chart -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (L : SourceLevi X M) (e : Weighted.HeightImage M.α ≃+ Λ)
  (τ : TemperedOmega.{u} M)

/-- The positive square root of the ordinary modulus times the inducing phase. -/
def inducingFactor (s : RealTorus Λ) (m : rationalPoints M.G) : ℂ :=
  ((L.L.chart.root m : ℂ) / (L.L.chart.root 1 : ℂ)) *
    phase (e ((Weighted.twistedHeight M.α).height m)) s

/-- Locally constant sections on the rational group with normalized left covariance. -/
def sections (s : RealTorus Λ) : Submodule ℂ (rationalPoints X.G → τ.π) where
  carrier := {f | IsLocallyConstant f ∧
    ∀ m (a : L.L.chart.U) x,
      f (L.L.chart.i m * a.val * x) = inducingFactor L e s m • τ.π.representation m (f x)}
  zero_mem' := by
    refine ⟨IsLocallyConstant.zero, ?_⟩
    simp
  add_mem' := by
    rintro f g ⟨hf, cf⟩ ⟨hg, cg⟩
    refine ⟨hf.add hg, ?_⟩
    intro m a x
    simp only [Pi.add_apply, cf, cg, map_add, smul_add]
  smul_mem' := by
    rintro c f ⟨hf, cf⟩
    refine ⟨hf.comp (fun y => c • y), ?_⟩
    intro m a x
    simp only [Pi.smul_apply, cf, map_smul]
    exact smul_comm _ _ _

/-- Reconstruct each section from its restriction to the chosen compact subgroup. -/
def SameRestriction (R : ∀ s, sections L e τ 0 ≃ₗ[ℂ] sections L e τ s) : Prop :=
  ∀ s f k, k ∈ L.L.chart.K → (R s f).val k = f.val k

/-- Right translation and the twisted action of §2.5 (3) for all decompositions
of `x γ` as `j(m) x'` in the rational twisted space. -/
def Induces (R : ∀ s, sections L e τ 0 ≃ₗ[ℂ] sections L e τ s)
    (P : InducedAction Λ (rationalPoints X.G) (sections L e τ 0)) : Prop :=
  (∀ s g f x, (R s (P.ρ s g f)).val x = (R s f).val (x * g)) ∧
  ∀ s d f x m x', x * d = (rationalTwist X.α).right (L.L.chart.j m) x' →
    (R s (P.ρ s d (P.origin s f))).val x =
      ((X.D.ω x' : ℂ) * (L.L.chart.root m : ℂ) *
        phase (e ((Weighted.twistedHeight M.α).height m)) s) •
        τ.π.representation m (τ.A ((R s f).val x'))

/-- Realization in one compact picture, including admissibility, covariance,
and the transformation of both operators under the ambient imaginary torus. -/
def TwistedInductionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} (L : SourceLevi X M)
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (e : Weighted.HeightImage M.α ≃+ Λ) (τ : TemperedOmega.{u} M),
    AdmissibleCharacter X → FullLattice Λ →
    (∃! R, SameRestriction L e τ R) ∧
    ∀ R, SameRestriction L e τ R →
      (∃! P, Induces L e τ R P) ∧
      ∀ P, Induces L e τ R P →
        (∀ s, Function.Bijective (P.origin s)) ∧
        (∀ s g f, P.ρ s (rationalPoints.mapEquiv X.α g) (P.origin s f) =
          (X.D.ω g : ℂ) • P.origin s (P.ρ s g f)) ∧
        (∀ s k, k ∈ L.L.chart.K → P.ρ s k = P.ρ 0 k) ∧
        (∀ C : Set (rationalPoints X.G), IsCompact C → ∃ A : Finset Λ, ∀ d ∈ C,
          ∃ T : Λ → Module.End ℂ (sections L e τ 0),
            ∀ s, (P.ρ s d).comp (P.origin s) = ∑ y ∈ A, phase y s • T y) ∧
        ∀ {B : Type w} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
          (g : Weighted.HeightImage X.α ≃+ Γ) (pull : RealTorus Γ →+ RealTorus Λ),
          FullLattice Γ → DualProjection (projectLinear L e g) pull →
          ∀ s t, P.ρ (s + pull t) =
            Langlands.twist (heightCharacter (basedAmbient L g).linear t) (P.ρ s) ∧
            P.origin (s + pull t) = phase (basedAmbient L g).origin t • P.origin s

end Langlands.Stabilization.Local.WeightedPadic
