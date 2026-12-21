import Langlands.Endoscopy.Weighted.DensityCoupling
import Langlands.Endoscopy.Weighted.OrbitDeformation

/-! # From a unipotent density to an orbit chart -/

noncomputable section
open Classical Filter Topology MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe t m

attribute [local instance] radicalTop radicalMeasurable

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)}

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

/-- The measure on the unipotent variable, its local density, a product
coordinate map and the test in these coordinates. -/
structure DensityData (R : RadicalOrbit F S) where
  X : Type t
  [mX : MeasurableSpace X]
  ν : Measure X
  dx : Measure X
  [sν : SigmaFinite ν]
  [sx : SigmaFinite dx]
  Z : Type t
  [mZ : MeasurableSpace Z]
  [bZ : StandardBorelSpace Z]
  τ : Measure Z
  [sτ : SigmaFinite τ]
  mass : ν Set.univ = (dx.prod τ) Set.univ
  T : Set X
  K : Set Z
  mT : MeasurableSet T
  mK : MeasurableSet K
  fT : dx T ≠ ∞
  fK : τ K ≠ ∞
  d : X → ℝ≥0∞
  md : Measurable d
  values : (d '' T).Countable
  bound : ∀ x ∈ T, d x ≤ τ K
  sections : (∀ z, τ {z} = 0) ∨ (∀ x ∈ T, d x = τ K)
  density : ν.restrict T = (dx.restrict T).withDensity d
  ξ : X → RationalPoint.levi R.χ
  compatible : ∀ᵐ x ∂ν, R.Compatible (ξ x)
  du : Measure (RationalPoint.unipotent R.χ)
  [hu : du.IsHaarMeasure]
  [su : SigmaFinite du]
  Y : Type m
  [tY : TopologicalSpace Y]
  [cY : CompactSpace Y]
  [mY : MeasurableSpace Y]
  [oY : OpensMeasurableSpace Y]
  dy : Measure Y
  [fy : IsFiniteMeasure dy]
  idx : Type
  [fi : Fintype idx]
  e : ((X × Z) × RationalPoint.unipotent R.χ) ≃ᵐ (idx → F)
  dz : Measure (idx → F)
  [haar : dz.IsAddHaarMeasure]
  volume : MeasurePreserving e ((dx.prod τ).prod du) dz
  W : Set (idx → F)
  compact : IsCompact W
  nonempty : W.Nonempty
  κ : X → ℂ
  mκ : Measurable κ
  bκ : ∃ B : ℝ, ∀ x ∈ T, ‖κ x‖ ≤ B
  test : Torus F I → Y → X → rationalPoints R.G → ℂ
  u : Torus F I → Y → (idx → F) → ℂ
  locallyConstant : ∀ y, ∀ z ∈ W, ∀ᶠ w in 𝓝 ((1 : Torus F I), y, z), u w.1 w.2.1 w.2.2 = u 1 y z
  support : ∀ᶠ b in 𝓝[positions F S] 1, ∀ y, ∀ᵐ x ∂ν, ∀ᵐ n : RationalPoint.unipotent R.χ ∂du,
    let v := test b y x ((R.a b * ξ x : RationalPoint.levi R.χ) * (n : rationalPoints R.G))
    (x ∉ T → v = 0) ∧ (x ∈ T → ∀ z ∈ K, v = W.indicator (fun a => κ x * u b y a) (e ((x,z),n)))

attribute [instance] DensityData.mX DensityData.sν DensityData.sx DensityData.mZ DensityData.bZ
  DensityData.sτ DensityData.hu DensityData.su DensityData.tY DensityData.cY DensityData.mY
  DensityData.oY DensityData.fy DensityData.fi DensityData.haar

namespace DensityData
variable {R : RadicalOrbit F S} (A : DensityData.{t,m} R)

/-- Only the section set and the original coefficient enter this function. -/
def coefficient (B : Set (A.X × A.Z)) (a : A.idx → F) : ℂ :=
  B.indicator (fun p => A.κ p.1) (A.e.symm a).1

/-- The orbit point and the Haar coordinates have separate projections.
These fields certify the chart with the same measures and test. -/
structure Coordinates where
  B : Set (A.X × A.Z)
  π : Measure (A.X × (A.X × A.Z))
  [sf : SigmaFinite π]
  joint : Joint A.ν (A.dx.prod A.τ) π
  agree : ∀ᵐ p ∂π, (p.1 ∈ A.T ↔ p.2 ∈ B) ∧ (p.1 ∈ A.T → p.1 = p.2.1)
  measurable : Measurable (A.coefficient B)
  bounded : ∃ L : ℝ, ∀ a ∈ A.W, ‖A.coefficient B a‖ ≤ L
  compatible : ∀ᵐ p ∂π, R.Compatible (A.ξ p.1)
  volume : MeasurePreserving (fun q : (A.X × (A.X × A.Z)) × RationalPoint.unipotent R.χ =>
    A.e (q.1.2, q.2)) (π.prod A.du) A.dz
  support : ∀ᶠ b in 𝓝[positions F S] 1, ∀ y, ∀ᵐ p ∂π, ∀ᵐ n : RationalPoint.unipotent R.χ ∂A.du,
    A.test b y p.1 ((R.a b * A.ξ p.1 : RationalPoint.levi R.χ) * (n : rationalPoints R.G)) =
      A.W.indicator (fun a => A.coefficient B a * A.u b y a) (A.e (p.2, n))

attribute [instance] Coordinates.sf

variable {A}

/-- The empty list permits any degree bound for subsequent extremal vectors. -/
def Coordinates.chart (Q : A.Coordinates) (D : ℕ) : OrbitChart.{t,m} R D where
  X := A.X × (A.X × A.Z)
  dx := Q.π
  ξ := fun p => A.ξ p.1
  du := A.du
  Y := A.Y
  dy := A.dy
  test := fun b y p => A.test b y p.1
  L := { J := I ⊕ I, «ι» := A.idx, Ω := Empty, κ := Empty, «μ» := A.dz, K := A.W,
         compact := A.compact, φ := A.coefficient Q.B, measurable := Q.measurable,
         bounded := Q.bounded, absolute := Empty.elim, P := Empty.elim,
         degree := fun _ ω => Empty.elim ω }
  j := id
  θ := fun q => A.e (q.1.2, q.2)
  u := A.u
  compatible := Q.compatible
  coordinates := Q.volume
  nonvanishing := fun ω => Empty.elim ω
  locallyConstant := A.locallyConstant
  support := Q.support

end DensityData

def DensityChartStatement : Prop :=
  ∀ {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}
    (A : DensityData.{t,m} R), Nonempty A.Coordinates

end Langlands.Endoscopy.Weighted.Unramified
