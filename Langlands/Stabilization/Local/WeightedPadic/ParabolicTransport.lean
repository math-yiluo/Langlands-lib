import Langlands.Stabilization.Local.WeightedPadic.ChangeParabolic

/-! # Ratios of standard operators across a single wall -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily WeightedReal
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v r w w'

namespace WeightBlock

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {a : Submodule ℝ B} {V : Type w} [AddCommGroup V] [Module ℂ V]
  {V' : Type w'} [AddCommGroup V'] [Module ℂ V']
  (D : WeightBlock.{v,w,r,0} Λ V a) (D' : WeightBlock.{v,w',r,0} Λ V' a)
  (s : RealTorus Λ)

/-- Variation of the forward operator from its value at zero displacement. -/
def forwardRatio (Q : Finset B) (ℓ : StrongDual ℝ a) : D.H →L[ℂ] D.H :=
  (D.J s Q 0).inverse.comp (D.J s Q ℓ)

/-- Variation of the inverse product of the two standard operators. -/
def muRatio (Q : Finset B) (ℓ : StrongDual ℝ a) : D.H →L[ℂ] D.H :=
  RegularWeight.product a (D.J s) (D.opp s) Q 0 *
    Ring.inverse (RegularWeight.product a (D.J s) (D.opp s) Q ℓ)

/-- The two distance-additive composition rules, in ratios that remove the
normalization of the quotient Haar measures. The old base contains `α`.
`U` is the relative product for crossing the wall and returning. -/
def WallTransport (R : Finset B) (α : B) (v : a)
    (A : StrongDual ℝ a → D.H →L[ℂ] D'.H) (U : ℝ → D.H →L[ℂ] D.H) : Prop :=
  ContinuousAt A 0 ∧ (A 0).IsInvertible ∧ U 0 = 1 ∧ DifferentiableAt ℝ U 0 ∧
    ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ a), ∀ Q ∈ parabolics R a,
      Commute (D.forwardRatio s Q ℓ) (U ((2 : ℝ)⁻¹ * ℓ v)) ∧
      Commute (U (ℓ v)) (U ((2 : ℝ)⁻¹ * ℓ v)) ∧
      (α ∈ Q →
        (D'.forwardRatio s Q ℓ).comp (A ℓ) = (A 0).comp (D.forwardRatio s Q ℓ * U (ℓ v)) ∧
        (D'.muRatio s Q ℓ).comp ((A 0).comp (U (ℓ v))) = (A 0).comp (D.muRatio s Q ℓ)) ∧
      (α ∉ Q →
        (D'.forwardRatio s Q ℓ).comp (A ℓ) = (A 0).comp (D.forwardRatio s Q ℓ) ∧
        (D'.muRatio s Q ℓ).comp (A 0) = (A 0).comp (D.muRatio s Q ℓ * U (ℓ v)))

end WeightBlock

/-- At a dense set of parameters the change of compact picture intertwines the
integrated actions on a common level and satisfies the two ratio identities. -/
def AdjacentTransportStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L L' : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a)
    (C' : RationalChambers L' e R a), FullLattice Λ → AdmissibleCharacter X →
    C'.A.parabolic = C.A.parabolic → C'.realize = C.realize →
    ∀ α ∈ R, ∀ v : a, restrictedRoot a α = v →
    IsAdjacentAlong R a C.A.base.val C'.A.base.val v →
    ∀ (τ : TemperedOmega.{u} M) N D S D' S',
    C.IsWeightBlock τ N D S → C'.IsWeightBlock τ N D' S' →
    ∀ R₀ P R₁ P', SameRestriction C.baseChart e τ R₀ → Induces C.baseChart e τ R₀ P →
    SameRestriction C'.baseChart e τ R₁ → Induces C'.baseChart e τ R₁ P' →
    Dense {s | s ∈ S ∧ s ∈ S' ∧ ∃ A U, D.WallTransport D' s R α v A U ∧
      ∀ f (T : C.Space τ →ₗ[ℂ] D.H) (T' : C'.Space τ →ₗ[ℂ] D'.H),
        (P.integrated X.D.dg s f).val = D.incl.comp T →
        (P'.integrated X.D.dg s f).val = D'.incl.comp T' →
        (T'.comp D'.incl).comp (A 0).toLinearMap = (A 0).toLinearMap.comp (T.comp D.incl)}

/-- Reduction of independence to the single-wall composition and equivariance
laws, regularity at fixed levels and vanishing in the excluded central case. -/
def ChangeParabolicReductionStatement : Prop :=
  BlockRegularityStatement.{u,v,r} → CentralVanishingStatement.{u,v,r} →
    AdjacentTransportStatement.{u,v,r} → ChangeParabolicStatement.{u,v,r}

#check AdjacentTransportStatement
#check ChangeParabolicReductionStatement

end Langlands.Stabilization.Local.WeightedPadic
