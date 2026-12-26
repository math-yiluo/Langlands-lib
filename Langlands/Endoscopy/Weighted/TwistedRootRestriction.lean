import Langlands.Endoscopy.Weighted.RootCoefficientInduction
import Langlands.Endoscopy.Weighted.BasisRestriction

/-! # Twisted coefficients on an intermediate center -/

noncomputable section
open Classical Filter Topology
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted.Unramified
open LogGerm BasisRestriction
universe t e f g u

/-- The two ordinary root lists keep only roots nonzero on the final twisted
center. The twisted lists may include roots that restrict to zero there. -/
def CentralizerRootData (F : Type t) [Field F] [TopologicalSpace F]
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) {Ω Ω' : Type} (q : Ω → Ω') (x : Ω → E) (y : Ω' → E)
    (c : Ω → ℝ) (d : Ω' → ℝ) : Prop :=
  ∃ (B A K J : Type) (_ : Fintype B) (_ : Fintype A) (_ : Fintype K) (_ : Fintype J)
    (D : RootMultiples B K) (T : RootMultiples A J)
    (p : B → A) (s : B → Ω) (r : A → Ω')
    (W : Type f) (_ : AddCommGroup W) (_ : Module ℝ W)
    (V : Type g) (_ : AddCommGroup V) (_ : Module ℝ V)
    (π : W →ₗ[ℝ] V) (μ : W →ₗ[ℝ] E) (ν : V →ₗ[ℝ] E)
    (Y ρ : B → W) (X σ : A → V),
    (∀ b, q (s b) = r (p b)) ∧ (∀ z, U.starProjection (μ z) = ν (π z)) ∧
    (∀ b, y (q (s b)) ≠ 0) ∧ (∀ a, y (r a) ≠ 0) ∧
    (∀ b b', b' ∈ D.above b → p b' ∈ T.above (p b)) ∧
    (∀ a, Set.InjOn D.ray ↑(D.firstOver T p a)) ∧
    D.Expansion Y ρ ∧ T.Expansion X σ ∧
    (∀ a, PoleComparison F (fun _ : ↥(D.firstOver T p a) => ()) (fun _ => X a)
      (fun b => π (Y b.val))) ∧
    (∀ i, y (q i) ≠ 0 → c i • x i = rootSum s (μ ∘ ρ) i) ∧
    (∀ j, y j ≠ 0 → d j • y j = rootSum r (ν ∘ σ) j)

/-- Induction of the twisted vectors and specialization of the signed
coefficient near a point of the smaller torus off its singular walls. -/
def TwistedRootRestrictionStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {ι : Type u} [SemilatticeSup ι] [OrderBot ι] [Fintype ι]
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D : LeviSpaces ι E) (L : ι) {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']
    (q : Ω → Ω') (x : Ω → E) (y : Ω' → E) (c : Ω → ℝ) (d : Ω' → ℝ),
    (∀ i, (D.relative L)ᗮ.starProjection (x i) = y (q i)) →
    CentralizerRootData.{t,e,f,g} F (D.relative L)ᗮ q x y c d →
    (∀ j, d j • y j = ∑ i with q i = j, (D.relative L)ᗮ.starProjection (c i • x i)) ∧
    ∀ (R : ι), L ≤ R → HasFlats D L R x →
    ∀ {I K : Type} [Fintype I] [Fintype K] (χ : Ω → I → ℤ) (ψ : Ω' → K → ℤ)
      (a₀ : Torus F I) (b : Torus F K),
    (∀ i, y (q i) ≠ 0 → eval (χ i) a₀ = eval (ψ (q i)) b) →
    (∀ i, y (q i) ≠ 0 → eval (ψ (q i)) b ≠ (eval (ψ (q i)) b)⁻¹) →
    ∀ᶠ a in 𝓝 a₀,
      D.inducedCoefficient L R (fun B => onFlat (D.relative B) x (weight χ c a)) =
        onFlat (D.relative R ⊓ (D.relative L)ᗮ) y (weight ψ d b)

end Langlands.Endoscopy.Weighted.Unramified
