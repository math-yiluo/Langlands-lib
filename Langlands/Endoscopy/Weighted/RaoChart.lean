import Langlands.Endoscopy.Weighted.RaoDensity
import Langlands.Endoscopy.Weighted.DensityChart

/-! # Compact coordinates for the unipotent integral -/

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
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : ProperSpace F :=
  .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

/-- A global vector space parametrization. Only points in the open orbit
need to satisfy the compatibility condition for the radical. -/
structure RaoData (R : RadicalOrbit F S) where
  α : Type
  β : Type
  J : Type
  [fa : Fintype α]
  [fb : Fintype β]
  [fj : Fintype J]
  dx : Measure (α → F)
  [hx : dx.IsAddHaarMeasure]
  τ : Measure (β → F)
  [hz : τ.IsAddHaarMeasure]
  O : Set (α → F)
  P : MvPolynomial α F
  isOpen : IsOpen O
  nonzero : ∃ x ∈ O, MvPolynomial.eval x P ≠ 0
  dilation : Nonempty α → Nonempty β ∧ ∃ a : F, 1 < ‖a‖ ∧ Set.MapsTo (fun x => a • x) O O
  point : IsEmpty α → IsEmpty β ∧ ∀ x, raoDensity O P x = τ Set.univ
  ξ : (α → F) → RationalPoint.levi R.χ
  compatible : ∀ x ∈ O, R.Compatible (ξ x)
  closed : IsClosedEmbedding (fun p : (α → F) × RationalPoint.unipotent R.χ =>
    (ξ p.1 : rationalPoints R.G) * p.2.val)
  shift : ContinuousAt (fun b => (R.a b : rationalPoints R.G)) 1
  du : Measure (RationalPoint.unipotent R.χ)
  [hu : du.IsHaarMeasure]
  [su : SigmaFinite du]
  e : (((α → F) × (β → F)) × RationalPoint.unipotent R.χ) ≃ᵐ (J → F)
  forward : Continuous e
  inverse : Continuous e.symm
  dz : Measure (J → F)
  [haar : dz.IsAddHaarMeasure]
  volume : MeasurePreserving e ((dx.prod τ).prod du) dz
  Y : Type m
  [tY : TopologicalSpace Y]
  [cY : CompactSpace Y]
  [mY : MeasurableSpace Y]
  [oY : OpensMeasurableSpace Y]
  dy : Measure Y
  [fy : IsFiniteMeasure dy]
  κ : (α → F) → ℂ
  measurable : Measurable κ
  bounded : ∃ B : ℝ, ∀ x, ‖κ x‖ ≤ B
  h : Y × rationalPoints R.G → ℂ
  smooth : IsLocallyConstant h
  compact : HasCompactSupport h

attribute [instance] RaoData.fa RaoData.fb RaoData.fj RaoData.hx RaoData.hz RaoData.hu
  RaoData.su RaoData.haar RaoData.tY RaoData.cY RaoData.mY RaoData.oY RaoData.fy

namespace RaoData
variable {R : RadicalOrbit F S} (D : RaoData.{t,m} R)

abbrev ν := D.dx.withDensity (raoDensity D.O D.P)

/-- The function in additive coordinates does not include the character. -/
def u (b : Torus F I) (y : D.Y) (w : D.J → F) : ℂ :=
  let p := D.e.symm w
  D.h (y, (R.a b * D.ξ p.1.1 : RationalPoint.levi R.χ) * p.2.val)

/-- The compact sets and measure facts for the resulting density chart.
The support assertion is pointwise, prior to discarding null sets. -/
structure Box where
  T : Set (D.α → F)
  K : Set (D.β → F)
  L : Set (RationalPoint.unipotent R.χ)
  W : Set (D.J → F)
  compactT : IsCompact T
  compactK : IsCompact K
  compactL : IsCompact L
  compactW : IsCompact W
  nonempty : W.Nonempty
  inside : ∀ x ∈ T, ∀ z ∈ K, ∀ n ∈ L, D.e ((x,z),n) ∈ W
  bound : ∀ x ∈ T, raoDensity D.O D.P x ≤ D.τ K
  sections : (∀ z, D.τ {z} = 0) ∨ (∀ x ∈ T, raoDensity D.O D.P x = D.τ K)
  density : D.ν.restrict T = (D.dx.restrict T).withDensity (raoDensity D.O D.P)
  [sν : SigmaFinite D.ν]
  mass : D.ν Set.univ = (D.dx.prod D.τ) Set.univ
  md : Measurable (raoDensity D.O D.P)
  values : (Set.range (raoDensity D.O D.P)).Countable
  onOrbit : ∀ᵐ x ∂D.ν, x ∈ D.O
  lc : ∀ y z, ∀ᶠ w in 𝓝 ((1 : Torus F I), y, z), D.u w.1 w.2.1 w.2.2 = D.u 1 y z
  support : ∀ᶠ b in 𝓝 (1 : Torus F I), ∀ y x (n : RationalPoint.unipotent R.χ),
    D.h (y, (R.a b * D.ξ x : RationalPoint.levi R.χ) * n.val) ≠ 0 → x ∈ T ∧ n ∈ L

variable {D}

/-- The test in the original variable retains the character. The
compact parameter and all the Haar measures are unchanged. -/
def Box.data (C : D.Box) : DensityData.{t,m} R where
  X := D.α → F
  ν := D.ν
  dx := D.dx
  sν := C.sν
  Z := D.β → F
  τ := D.τ
  mass := C.mass
  T := C.T
  K := C.K
  mT := C.compactT.measurableSet
  mK := C.compactK.measurableSet
  fT := C.compactT.measure_ne_top
  fK := C.compactK.measure_ne_top
  d := raoDensity D.O D.P
  md := C.md
  values := C.values.mono (Set.image_subset_range _ _)
  bound := C.bound
  sections := C.sections
  density := C.density
  ξ := D.ξ
  compatible := C.onOrbit.mono D.compatible
  du := D.du
  Y := D.Y
  dy := D.dy
  idx := D.J
  e := D.e
  dz := D.dz
  volume := D.volume
  W := C.W
  compact := C.compactW
  nonempty := C.nonempty
  κ := D.κ
  mκ := D.measurable
  bκ := D.bounded.imp fun _ hb x _ => hb x
  test := fun _ y x g => D.κ x * D.h (y,g)
  u := D.u
  locallyConstant := fun y z _ => C.lc y z
  support := by
    filter_upwards [C.support.filter_mono nhdsWithin_le_nhds] with b hb
    intro y
    refine Eventually.of_forall fun x => Eventually.of_forall fun n => ?_
    dsimp only
    constructor
    · intro hx
      rw [show D.h (y, (R.a b * D.ξ x : RationalPoint.levi R.χ) * n.val) = 0 from
        by_contra fun h => hx (hb y x n h).1, mul_zero]
    · intro hx z hz
      by_cases hw : D.e ((x,z),n) ∈ C.W
      · rw [Set.indicator_of_mem hw]
        simp only [u, MeasurableEquiv.symm_apply_apply]
      · rw [Set.indicator_of_notMem hw]
        rw [show D.h (y, (R.a b * D.ξ x : RationalPoint.levi R.χ) * n.val) = 0 from
          by_contra fun h => hw (C.inside x hx z hz n (hb y x n h).2), mul_zero]

end RaoData

/-- Prescribed compact regions may be included for the reference
parabolic, independently of the support of the test function. -/
def RaoChartStatement : Prop :=
  ∀ {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}
    [IsTopologicalGroup (rationalPoints R.G)] (D : RaoData.{t,m} R)
    (T₀ : Set (D.α → F)) (L₀ : Set (RationalPoint.unipotent R.χ)),
    IsCompact T₀ → IsCompact L₀ → ∃ C : D.Box, T₀ ⊆ C.T ∧ L₀ ⊆ C.L

end Langlands.Endoscopy.Weighted.Unramified
