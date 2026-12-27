import Langlands.Stabilization.Local.WeightedPadic.StandardIntertwining
import Langlands.Stabilization.Local.WeightedPadic.RationalChambers

/-! # Regularity of the twisted rational chamber operator on fixed spaces -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ} {R : Finset B} {a : Submodule ℝ B}
  (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M)

namespace RationalChambers

abbrev baseChart := C.chart C.A.base

abbrev Block := WeightBlock.{v,u,r,0} Λ (sections C.baseChart e τ 0) a

/-- The twists that are trivial on the kernel of the projection of heights. -/
def Ambient (t : RealTorus Λ) : Prop :=
  ∀ x : Λ, (C.realize x.val).val ∈ relativeSpace R a → phase x t = 1

/-- At the chosen level use the standard operator of the two parabolics in both
orders, evaluated at the same shift, in a single set of coordinates. -/
def StandardPair (N : OpenSubgroup (rationalPoints X.G)) (D : C.Block τ)
    (S : Set (RealTorus Λ)) (T : ↥(parabolics R a)) : Prop :=
  let Q := C.chart T
  FiniteDimensional ℂ (D.K T.val) ∧
  ∃ (j : D.K T.val →ₗ[ℂ] sections Q e τ 0)
    (m : RadicalMeasure C.baseChart Q) (m' : RadicalMeasure Q C.baseChart)
    (J : IntertwinerFraction Λ D.H (D.K T.val)) (J' : IntertwinerFraction Λ (D.K T.val) D.H),
    FixedBlock Q e τ N j ∧
    J.Continues C.baseChart Q e τ m D.incl j ∧ J'.Continues Q C.baseChart e τ m' j D.incl ∧
    J.Relative C.baseChart e ∧ J'.Relative Q e ∧ S ⊆ J.regular ∩ J'.regular ∧
    ∀ s ℓ, D.J s T.val ℓ = J.imaginary (s + C.shift ℓ) ∧
      D.opp s T.val ℓ = J'.imaginary (s + C.shift ℓ)

/-- The block is the full space of level `N`, with rational continuation of the
chamber weight through the entire unitary torus. -/
def IsWeightBlock (N : OpenSubgroup (rationalPoints X.G)) (D : C.Block τ)
    (S : Set (RealTorus Λ)) : Prop :=
  N.toSubgroup ≤ C.baseChart.L.chart.K ∧ FixedBlock C.baseChart e τ N D.incl ∧
  IsOpen S ∧ Dense S ∧ (∀ s ∈ S, ∀ t, C.Ambient t → s + t ∈ S) ∧
  (∀ T, C.StandardPair τ N D S T) ∧
  (∀ T ∉ parabolics R a, ∀ s, D.J s T = 0 ∧ D.opp s T = 0) ∧ D.Regular R S

end RationalChambers

/-- Existence and regularity for the full and half shifts, ambient invariance and
compatibility between arbitrary fixed spaces, including at singular parameters. -/
def BlockRegularityStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M),
    FullLattice Λ →
    (∀ N : OpenSubgroup (rationalPoints X.G), N.toSubgroup ≤ C.baseChart.L.chart.K →
      ∃ D S, C.IsWeightBlock τ N D S) ∧
    ∀ N D S, C.IsWeightBlock τ N D S →
      (∀ s t, C.Ambient t → D.J (s + t) = D.J s ∧ D.opp (s + t) = D.opp s) ∧
      ∀ N' D' S', C.IsWeightBlock τ N' D' S' → ∀ (x : D.H) (y : D'.H), D.incl x = D'.incl y →
        ∀ s, D.incl (D.weight s x) = D'.incl (D'.weight s y)

end Langlands.Stabilization.Local.WeightedPadic
