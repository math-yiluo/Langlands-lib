import Langlands.Stabilization.Local.Archimedean.RealTrace
import Langlands.Stabilization.Local.Archimedean.TraceCombination

/-! # The stable local trace formula on a real torus chart (MW IX.8.5) -/

noncomputable section
open MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
namespace Langlands.Stabilization.Local.Archimedean
open CompactSystem WeightedReal
universe w k
open Langlands.Endoscopy Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

variable {M : RealLevi} {D : Submodule ℂ (M.smoothTest →ₗ[ℂ] ℂ)}
  {Idx : Type w} (N : Idx → RealIntegralNode M D) (R : ∀ H, RealInvariantRows (N H))
  {B : Idx → Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  (S : StableSystem.{0,0,w,0,k} (fun H => (N H).tests) B W)

/-- Invariant weighted integrals before stable subtraction. -/
def realInvariantRow (δ : D) : Row (fun H => (N H).tests) ℂ :=
  fun H => (R H).ordinary (N H).top δ

/-- Stable weighted integrals on stable test classes. -/
def realStableRow (δ : D) : Row B ℂ := S.stable (realInvariantRow N R δ)

/-- The finite family of normalized orbital generators in the common Levi
span and the auxiliary geometric tests. -/
structure StableTraceChart (G : Idx) (T : Type) where
  Z : Type
  [meas : MeasurableSpace Z]
  vol : Measure Z
  X : Type
  [finite : Fintype X]
  orbit : X → Z → OrbitalDatum ((N G).Y (N G).top).X.neutral
  test : T → Z → ℂ
  control : TraceControl T

attribute [instance] StableTraceChart.finite StableTraceChart.meas

namespace StableTraceChart
variable {N} {G : Idx} {T : Type} (H : StableTraceChart N G T)

def ordinaryDist (i : H.X) (x : H.Z) : D :=
  Submodule.inclusion ((N G).span (N G).top).ge (((N G).Y (N G).top).generator (H.orbit i x))

def stableDist (x : H.Z) : D := ∑ i, H.ordinaryDist i x

variable (K : CompactTranslates (N G).tests)

/-- Restriction of the stable projection to the image of the finite tests. -/
abbrev stableClasses := Set.range fun f : K.classes => S.proj G f.val

def project (f : K.classes) : stableClasses S K := ⟨S.proj G f.val, f, rfl⟩

/-- Equation (1) split over rational classes and the unsigned terms of (2). -/
def term : H.X ⊕ S.Proper G → K.classes → H.Z → ℂ
  | .inl i, f, x => realInvariantRow N R (H.ordinaryDist i x) G f.val
  | .inr s, f, x => realStableRow N R S (H.stableDist x) (S.child G s) (S.transfer G s f.val)

def weight : H.X ⊕ S.Proper G → ℂ := Sum.elim (fun _ => 1) (fun s => -S.coeff G s)

def input (b : H.X ⊕ S.Proper G) (a : T) (f : K.classes) : ℂ :=
  ∫ x, H.test a x * H.term R S K b f x ∂H.vol

def pairing (a : T) (f : stableClasses S K) : ℂ :=
  ∫ x, H.test a x * realStableRow N R S (H.stableDist x) G f.val ∂H.vol

end StableTraceChart
open StableTraceChart

/-- IX.8.5 at a fixed group, given the ordinary trace expansions and
those on the proper endoscopic groups, on a common choice of columns. -/
def RealStableTraceStatement : Prop :=
  TraceEstimatesStatement.{0,0,0,0} → TraceMatrixStatement → TraceCombinationStatement →
  ∀ {M : RealLevi} {D : Submodule ℂ (M.smoothTest →ₗ[ℂ] ℂ)}
    {Idx : Type w} (N : Idx → RealIntegralNode M D) (R : ∀ H, RealInvariantRows (N H))
    {B : Idx → Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{0,0,w,0,k} (fun H => (N H).tests) B W)
    {G : Idx} {T : Type} (H : StableTraceChart N G T) (K : CompactTranslates (N G).tests)
    (U : TraceSpaces K.classes) (s : Set U.I) (lift : stableClasses S K → K.classes)
    (piece : H.X ⊕ S.Proper G → U.Piece H.control),
    (∀ a x, H.test a x ≠ 0 → S.Descends (realInvariantRow N R (H.stableDist x)) G) →
    (∀ b a f, Integrable (fun x => H.test a x * H.term R S K b f x) H.vol) →
    (∀ b, (piece b).Expands (H.input R S K b)) → U.FiniteSupport →
    (∀ g, project S K (lift g) = g) → (∀ g j, j ∉ s → U.χ (lift g) j = 0) →
    let v := fun a : T => ∑ b, H.weight S b • (piece b).out a
    (∀ j : s, H.control.Rapid (fun a => v a j.val)) ∧
    ∀ a, (U.restrict s lift).Represents (fun j => v a j.val) (H.pairing R S K a)

end Langlands.Stabilization.Local.Archimedean
