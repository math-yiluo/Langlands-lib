import Langlands.Endoscopy.Weighted.ClosedDiscChart
import Langlands.Endoscopy.Weighted.GeometricBranchPairs

/-! # Integral adelic cosets in closed-disc coordinates -/

noncomputable section
universe u v t w
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Langlands.Endoscopy.Weighted

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc DiscLoop TwistBaseChange HiggsFiber
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
attribute [local instance] TwistBaseChange.action rationalLabelGroup

open LangSubgroup LangSubgroup.IndexedOrbits

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom]
  (δ : ∀ x : X.left, Coordinate X x) {C : Over X.left}
  (a : Parameter X C (test (CommAlgCat.of k k))) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) (P : HiggsFiber X a χ h)
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom χ.left]
  (O : V.left.Opens)

local notation "R₀" => CommAlgCat.of k k
local notation "X₀" => BranchSplitting.Closed X.left
local notation "d₀" => fun x : X.left => FamilyDisc.discMap X x R₀ (δ x)
local notation "K₀" => fun x : X.left => CommRingCat.of (atPoint X x R₀)

/-- Integral frames on all closed discs, used to evaluate the local charts. -/
abbrev ClosedFrames := ∀ x : X₀, 𝟙_ _ ⟶ (P.pair.bundle.pullback (d₀ x)).X

variable (q : ClosedFrames X δ a χ h P)
  {W : Type v} {T : W → Type v} [∀ i, Group (T i)] {S : ∀ i, LangSubgroup (T i)}
  {Z : W → Type v} [∀ i, CommGroup (Z i)] {I : W → Type t}
  {Y : W → Type w} [∀ i, AddCommGroup (Y i)]
  (n : W → ℕ) (L : ∀ i, (S i).IndexedOrbits (Z i) (I i) (Y i))
  (H : ∀ i, (L i).orbits.GeometricTest)

/-- Match closed points with cyclic branches and compare their groups,
full levels and integral tests in the chosen disc frames. -/
structure DiscBranchCharts where
  index : X₀ ≃ Branch n
  chart : ∀ x : X₀, ClosedDiscChart X δ a χ h P x (q x) O
    (S (index x).1).integral (H (index x).1).keep

namespace DiscBranchCharts
variable {X δ a χ h P O q n L H} (D : DiscBranchCharts X δ a χ h P O q n L H)
  (s : Finset X.left) (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
  {rs : C.left.Opens} (he : E.IsGerbePresentation O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range ((away X (CommAlgCat.of k k) s hs).hom ≫ a.left) ⊆ rs)

local notation "δ₀" => fun x : s => δ x
local notation "q₀" => fun x : s => q (Subtype.mk x (hs x))
abbrev SpringerAt (x : s) := (fixedDatum (k := K₀ x)
  (referenceField (k := K₀ x) P (d := d₀ x) (q₀ x)) O).fibre.toFunctor.obj (selfTest (K₀ x))
local notation "M₀" => SpringerAt (q := q) (O := O) s hs
local notation "A₀" => localLabel X R₀ δ a J
local notation "Y₀" => LoopSpringer X R₀ s δ₀ a χ h P q₀ O

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] in
include hi in
theorem regular_off (x : X.left) (hx : x ∉ s) : Set.range (d₀ x ≫ a.left) ⊆ rs := by
  let i : ({x} : Finset X.left) := ⟨x, Finset.mem_singleton_self x⟩
  let f := discAway X R₀ s hs {x} (fun j => δ j) i hx
  have e : f.left ≫ (away X R₀ s hs).hom = d₀ x := Over.w f
  rw [← e, Category.assoc]
  rintro _ ⟨z, rfl⟩
  exact hi ⟨_, rfl⟩

local notation "h₀" => regular_off (δ := δ) (s := s) (hs := hs) hi

/-- The local comparisons with the origin condition needed for finite support. -/
def splitting : BranchSplitting s (IntegralAt n L H) (atOrigin n L H) M₀ A₀ where
  index := D.index
  closed := hs
  marked x := (D.chart ⟨x,hs x⟩).marked
  away x h' hx := (D.chart ⟨x,h'⟩).unmarked E he hu (h₀ x hx)
  neutral x h' hx := (D.chart ⟨x,h'⟩).unmarked_unit E he hu (h₀ x hx)

local notation "D₀" => splitting E D s hs he hu hi

/-- Integral cosets as a tuple of Springer points and a finitely supported
family of Picard classes trivial at the marks. -/
def coordinates : IntegralCosets n L H ≃ (Y₀ × awayClasses s A₀) := pairEquiv n L H D₀

end DiscBranchCharts
end Langlands.Ngo.Hitchin.DiscProduct
