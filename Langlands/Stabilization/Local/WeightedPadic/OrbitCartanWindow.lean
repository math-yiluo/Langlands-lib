import Langlands.Stabilization.Local.WeightedPadic.OrbitMatrix
import Langlands.Stabilization.Local.WeightedPadic.OrbitCentralCut
import Langlands.Stabilization.Local.WeightedPadic.RationalFixedApartment
import Langlands.Stabilization.Local.WeightedPadic.SemistandardCompact
import Langlands.BruhatTits.Cartan.CentralizerValuation

/-! # Cartan truncation on the quotient by the fixed center -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology RealInnerProductSpace TensorProduct

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme GroupScheme.RealTorusSpace Endoscopy Endoscopy.SimultaneousTransfer
open BruhatTits.Cartan Plancherel
open scoped Endoscopy.SimultaneousTransfer.PointInstances

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (X : SourceSpace F)

/-- Moving valuation of a class modulo the fixed center. -/
def orbitMovingHeight (q : rationalPoints X.G ⧸ fixedCenter X) :
    rationalDiscreteValuationImage X.G :=
  rationalValuationImageProjection X.G (q.out⁻¹ * rationalPoints.mapEquiv X.α q.out)

/-- Cartan projection in log-absolute-value coordinates, and an integral lattice
in the full fixed apartment for the based action of the twist. -/
structure OrbitCartanFrame where
  S : CommGroupScheme (Spec (CommRingCat.of F))
  i : S.toGrp ⟶ X.G
  maximal : IsMaximalSplitTorus i
  A : BasedApartmentAction X.α i
  K : Subgroup (rationalPoints X.G)
  special : SemistandardCompact i K
  M : GroupScheme (Spec (CommRingCat.of F))
  j : M ⟶ X.G
  closed : IsClosedSubgroup j
  centralizer : (torusCentralizer i).IsRepresentedBy j
  s : S.toGrp ⟶ M
  factor : s ≫ j = i
  bij : Function.Bijective (restrictionEvaluation s)
  H : rationalPoints X.G → V S
  cover : ∀ g, ∃ (a b : K) (z : rationalPoints M), z⁻¹ ∈ dominantCentralizer i A.ν s bij ∧
    g = a.val * rationalPoints.map j z * b.val
  height : ∀ (a b : K) (z : rationalPoints M), z⁻¹ ∈ dominantCentralizer i A.ν s bij →
    H (a.val * rationalPoints.map j z * b.val) = -(centralizerValuation s bij z).toAdd
  r : ℕ
  D : RationalApartmentMetric X.α i r
  d : ℕ
  U : RationalFixedApartment D A.σ d
  B : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))
  integral : ∀ l, ∃ ξ : cocharacterLattice S, U.f (B l) = (1 : ℝ) ⊗ₜ[ℤ] ξ
  v : Fin d → ℤ
  regular : ∀ α ∈ positiveRelativeRoots i A.ν,
    0 < eval S α (U.f (∑ l, (v l : ℝ) • B l))

variable {X}

namespace OrbitCartanFrame
variable (C : OrbitCartanFrame X)

/-- The refinement denominator starts at one. -/
def parameter (k : ℕ) (x : Fin C.d → ℤ) : EuclideanSpace ℝ (Fin C.d) :=
  ((k : ℝ) + 1)⁻¹ • ∑ l, (x l : ℝ) • C.B l

/-- Test the projected difference against the dominant cone in the root span. -/
def full (k : ℕ) (x : Fin C.d → ℤ) : Set (rationalPoints X.G ⧸ fixedCenter X) :=
  {q | ∀ y ∈ Submodule.span ℝ (C.U.R : Set _),
    (∀ α ∈ positiveRelativeRoots C.i C.A.ν, 0 ≤ eval C.S α (C.U.f y)) →
      ⟪C.D.e (C.U.f y), C.D.e (C.H q.out)⟫ ≤ ⟪y, C.parameter k x⟫}

/-- Keep a finite set of moving central heights. -/
def cut (k : ℕ) (x : Fin C.d → ℤ) (E : Finset (rationalDiscreteValuationImage X.G)) :
    Set (rationalPoints X.G ⧸ fixedCenter X) :=
  C.full k x ∩ {q | orbitMovingHeight X q ∈ E}

end OrbitCartanFrame

/-- A common Cartan truncation, compact modulo the center before the additional
cut and compact modulo the fixed center afterwards. -/
structure OrbitCartan (X : SourceSpace F) where
  frame : OrbitCartanFrame X
  representatives : ∀ k x, ∃ L : Set (rationalPoints X.G),
    IsCompact L ∧ frame.full k x = centralRegion X L
  compact : ∀ k x E, IsCompact (frame.cut k x E)
  cap : ℤ → Finset (rationalDiscreteValuationImage X.G)
  cofinal : ∀ E : Finset (rationalDiscreteValuationImage X.G), ∀ᶠ b in atTop, E ⊆ cap b
  exhaustive : ∀ k (x : (Fin frame.d → ℤ) × ℤ)
    (L : Set (rationalPoints X.G ⧸ fixedCenter X)), IsCompact L →
      ∀ᶠ n : ℕ in atTop, L ⊆ frame.cut k (x.1 + n • frame.v) (cap (x.2 + n • (1 : ℤ)))

/-- The last integer controls only the finite height cut, even in fixed rank zero. -/
def OrbitCartan.window (C : OrbitCartan X) : OrbitWindow X where
  Λ := (Fin C.frame.d → ℤ) × ℤ
  v := (C.frame.v, 1)
  d := C.frame.d
  Y := { toFun := fun x l => (x.1 l : ℂ)
         map_zero' := by ext l; simp
         map_add' := by intros; ext l; simp }
  region k x := C.frame.cut k x.1 (C.cap x.2)
  compact k x := C.compact _ _ _
  exhaustive := C.exhaustive

/-- Existence of a Cartan window with a common valuation cutoff. -/
def OrbitCartanWindow : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    AdmissibleCharacter X → Nonempty (OrbitCartan X)

#check OrbitCartanWindow
#check OrbitCartan.window

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
