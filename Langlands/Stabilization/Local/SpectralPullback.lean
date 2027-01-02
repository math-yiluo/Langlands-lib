import Langlands.Stabilization.Local.EllipticMatrix
import Langlands.Stabilization.Local.EndoscopicCoefficient
import Langlands.Stabilization.Local.Weighted.Stable

/-! # Pulling stable spectral blocks back to the source trace basis in X.3.3 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexConjugate

namespace Langlands.Stabilization.Local.SpectralPullback
open GroupScheme Endoscopy.SimultaneousTransfer Spectral Weighted WeightedPadic EllipticMatrix
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F}
  {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {J : Type} [Fintype J]

/-- One virtual discrete trace, with the numerical data of X.3.3 (i). -/
structure Discrete (G : SourceSpace F) where
  n : ℕ
  τ : Fin n → TemperedOmega.{u} G
  c : Fin n → ℂ
  stabilizerOrder : ℕ
  positive : 0 < stabilizerOrder
  iota : ℂ

/-- One stable spectral matrix on a Levi of an elliptic datum. -/
structure Target (G : SourceSpace F) (Λ : AddSubgroup E) where
  D : LocalWeightedDatum G (WeilAt F)
  elliptic : D.datum.IsElliptic
  M : StableSpace F
  L : TargetLevi D.Y M
  I : Type
  [fin : Fintype I]
  χ : I → RealTorus Λ → M.tests.Q →ₗ[ℂ] ℂ
  b : I → I → ℂ

attribute [instance] Target.fin

variable (e : HeightImage G.α ≃+ Λ) (laws : DescentLaws.{0}) (C : SplitCentreAction G.α)
  (V : J → RealTorus Λ → Test G → ℂ) (key : J → Λ)

def Discrete.value (D : Discrete.{u} G) (s : RealTorus Λ) (f : Test G) : ℂ :=
  ∑ i, D.c i * (D.τ i).traceAt e s f

def Discrete.weight (D : Discrete.{u} G) : ℂ :=
  (D.stabilizerOrder : ℂ)⁻¹ * D.iota

def Target.constant (Y : Target G Λ) (f : Test G) : Y.M.tests.Q :=
  Y.L.restrict laws (Y.D.transfer (G.tests.classOf f))

def Target.value (Y : Target G Λ) (j : Y.I) (s : RealTorus Λ) (f : Test G) : ℂ :=
  Y.χ j s (Y.constant laws f)

def Target.weight (Y : Target G Λ) : ℂ :=
  endoscopicCoefficient C ⟨Y.D.datum, Y.elliptic⟩

/-- Coefficients are independent of both test and twist. A common unitary
factor allows for the origin of the inducing chart. -/
def Expands (z : Λ) (p : RealTorus Λ → Circle) (w : RealTorus Λ → Test G → ℂ) : Prop :=
  ∃ d : J → ℂ, (∀ j, d j ≠ 0 → key j = z) ∧
    ∀ s f, w s f = (p s : ℂ) * ∑ j, d j * V j s f

def Discrete.resolves (D : Discrete.{u} G) : Prop :=
  ∃ z p, Expands V key z p (D.value e)

def Target.resolves (Y : Target G Λ) : Prop :=
  (∀ f, Y.constant laws f = 0) ∨ ∃ z p, ∀ j, Expands V key z p (Y.value laws j)

variable {K H : Type} [Fintype K] [Fintype H] (D : K → Discrete.{u} G)
  (Y : H → Target G Λ) (f g : Test G)

def ordinary (s : RealTorus Λ) : ℂ :=
  ∑ k, (D k).weight * conj ((D k).value e s f) * (D k).value e s g

def transferred (s : RealTorus Λ) : ℂ :=
  ∑ d, (Y d).weight C * ∑ i, ∑ j, (Y d).b i j *
    conj ((Y d).value laws i s f) * (Y d).value laws j s g

def form (a : J → J → ℂ) (s : RealTorus Λ) : ℂ :=
  ∑ i, ∑ j, a i j * conj (V i s f) * V j s g

def Aligned (a : J → J → ℂ) : Prop := ∀ i j, a i j ≠ 0 → key i = key j

def Statement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F}
    {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (e : HeightImage G.α ≃+ Λ) (laws : DescentLaws.{0}) (C : SplitCentreAction G.α)
    {J : Type} [Fintype J] (V : J → RealTorus Λ → Test G → ℂ) (key : J → Λ)
    {K H : Type} [Fintype K] [Fintype H] (D : K → Discrete.{u} G) (Y : H → Target G Λ),
    (∀ k, (D k).resolves e V key) → (∀ d, (Y d).resolves laws V key) →
    ∃ a b : J → J → ℂ, Aligned key a ∧ Aligned key b ∧ Aligned key (a - b) ∧
      ∀ f g : Test G, ordinary e D f g = form V f g a ∧
        transferred laws C Y f g = form V f g b ∧
        ∀ (σ : Measure (RealTorus Λ)) [IsFiniteMeasure σ], CompactSpace (RealTorus Λ) →
          (∀ i h, Continuous (fun s => V i s h)) →
          Integrable (ordinary e D f g) σ ∧ Integrable (transferred laws C Y f g) σ ∧
          (∫ s, ordinary e D f g s ∂σ) - (∫ s, transferred laws C Y f g s ∂σ) =
            ∫ s, form V f g (a - b) s ∂σ

#check Target.resolves
#check form
#check Statement

end Langlands.Stabilization.Local.SpectralPullback
