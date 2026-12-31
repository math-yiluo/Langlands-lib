import Langlands.Endoscopy.Generic.TwistedMixed
import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.BaseChange.TwistedCharacter.Saturation
import Langlands.Algebra.ReductiveLieEquivFixedSubalgebra
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Sl2
import Mathlib.LinearAlgebra.Semisimple

/-! # Transverse charts at twisted semisimple points -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory LieAlgebra
open scoped CategoryTheory.MonObj _root_.Topology
namespace Langlands.Endoscopy.Generic
open GroupScheme SimultaneousTransfer HarmonicAnalysis BaseChange
open scoped SimultaneousTransfer.PointInstances

universe g

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [Zero X] [Zero Y]

/-- Twisted conjugation transports each moving fiber over `y` in a small box
onto a moving fiber of the same volume over `g y`. -/
def TransportsFibers (θ : G →* G) (Q : X × Y → G) (dx : Measure X) (U : Set X) (V V₀ : Set Y)
    (k : G) (g : Y → Y) : Prop :=
  V₀ ⊆ V ∧ Set.MapsTo g V₀ V ∧
  ∃ A A' : Set X, A.Nonempty ∧ IsCompact A ∧ IsOpen A ∧ A ⊆ U ∧
    A'.Nonempty ∧ IsCompact A' ∧ IsOpen A' ∧ A' ⊆ U ∧ dx A = dx A' ∧
    ∀ y ∈ V₀, twistedConjugationHomeomorph θ k '' ((fun x => Q (x,y)) '' A) =
      (fun x => Q (x,g y)) '' A'

/-- The geometry and measure of a compact product neighborhood. The orbit
parameter `p` splits into a moving coordinate and a stabilizer component. -/
def CompactTwistedBox (θ : G →* G) (Q : X × Y → G) (dg : Measure G)
    (dx : Measure X) (dy : Measure Y) (U : Set X) (V : Set Y) (P : OpenSubgroup G) : Prop :=
  IsCompact U ∧ IsOpen U ∧ 0 ∈ U ∧ IsCompact V ∧ IsOpen V ∧ 0 ∈ V ∧
  Measure.map Q ((dx.restrict U).prod (dy.restrict V)) = dg.restrict (Q '' (U ×ˢ V)) ∧
  IsCompact (P : Set G) ∧
  (∀ m ∈ U, ∃ k : P, ∀ y ∈ V, twistedConjugationHomeomorph θ k (Q (0,y)) = Q (m,y)) ∧
  ∃ (π : P → X) (τ : P → P) (ν : Measure P), Continuous π ∧ Continuous τ ∧
    IsProbabilityMeasure ν ∧ ν.IsMulRightInvariant ∧ Measure.map π ν = dx.restrict U ∧
    (∀ p, π p ∈ U) ∧ ∀ (p : P) m, m ∈ U → ∀ y ∈ V,
      ∃ m' ∈ U, ∃ y' ∈ V,
        twistedConjugationHomeomorph θ (τ p) (Q (m,y)) = Q (m',y') ∧
        twistedConjugationHomeomorph θ p (Q (0,y)) = Q (π p,y')

end

/-- Existence of compatible charts, invariant pairing and invariant parameters
at a point with semisimple twisted adjoint differential. -/
def SemisimpleTwistedChartStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G → ∀ (α : G ≅ G), FiniteGeometricOuterOrder α →
    ∀ (s : rationalPoints G), (adjointDifferential α s).IsSemisimple →
    ∀ (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure] (O : Set (rationalPoints G)), O ∈ 𝓝 1 →
    ∃ (X Y : Type) (_ : AddCommGroup X) (_ : Module F X) (_ : FiniteDimensional F X)
      (_ : TopologicalSpace X) (_ : IsModuleTopology F X) (_ : IsTopologicalAddGroup X)
      (_ : MeasurableSpace X) (_ : BorelSpace X)
      (_ : LieRing Y) (_ : LieAlgebra F Y) (_ : FiniteDimensional F Y)
      (_ : TopologicalSpace Y) (_ : IsModuleTopology F Y) (_ : IsTopologicalAddGroup Y)
      (_ : MeasurableSpace Y) (_ : BorelSpace Y)
      (_ : DistribMulAction (rationalPoints G) (X × Y))
      (_ : SMulCommClass (rationalPoints G) F (X × Y))
      (_ : ContinuousConstSMul (rationalPoints G) (X × Y))
      (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (χ : X × Y → Z)
      (B : LinearMap.BilinForm F (X × Y)) (β : LinearMap.BilinForm F Y)
      (dx : AdditiveHaarMeasure X) (dy : AdditiveHaarMeasure Y)
      (q e : OpenPartialHomeomorph (X × Y) (rationalPoints G))
      (U : Set X) (V : Set Y) (P : OpenSubgroup (rationalPoints G)),
      let θ := rationalPoints.map α.hom
      let Q := fun z => s * q z
      HasCentralRadical F Y ∧ β.IsSymm ∧ β.Nondegenerate ∧ β.lieInvariant Y ∧
      B.IsSymm ∧ B.Nondegenerate ∧ (∀ z y, B z (0,y) = β z.2 y) ∧
      (∀ (k : rationalPoints G) v w, B (k • v) (k • w) = B v w) ∧
      Continuous χ ∧ (∀ (k : rationalPoints G) v, χ (k • v) = χ v) ∧
      (∀ y, χ (0,y) = χ 0 → y = 0 ∨ ∃ h w, IsSl2Triple h y w) ∧
      MixedTranslation F q e ∧ (∀ (k : rationalPoints G) z, z ∈ e.source →
        k • z ∈ e.source → e (k • z) = k * e z * k⁻¹) ∧
      U ×ˢ V ⊆ q.source ∧ (P : Set (rationalPoints G)) ⊆ O ∧
      CompactTwistedBox θ Q dg dx.measure dy.measure U V P ∧
      (∃ V₀ ∈ 𝓝 (0 : Y), ∀ᶠ x in 𝓝 (0 : Y), ∃ (k : P) (g : Y ≃ₗ⁅F⁆ Y),
        (∀ y, HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • ((ad F Y x ^ n) y)) (g y)) ∧
        TransportsFibers θ Q dx.measure U V V₀ k g) ∧
      ∀ h z w : Y, IsSl2Triple h z w → ∀ t : Fˣ, ∃ (k : rationalPoints G) (g : Y ≃ₗ⁅F⁆ Y),
        (∀ (y : Y) (m : ℤ), ⁅h,y⁆ = (m : F) • y → g y = ((t : F) ^ m) • y) ∧
        ∃ V₀ ∈ 𝓝 (0 : Y), TransportsFibers θ Q dx.measure U V V₀ k g

#check @TransportsFibers
#check @CompactTwistedBox
#check SemisimpleTwistedChartStatement
end Langlands.Endoscopy.Generic
