import Langlands.Endoscopy.Weighted.DiscBranchCharts

/-! # Principal translations in the closed-disc coordinates of a geometric cut -/

noncomputable section
universe u v t w
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace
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

variable (q : ClosedFrames X δ a χ h P)
  {W : Type v} {T : W → Type v} [∀ i, Group (T i)] {S : ∀ i, LangSubgroup (T i)}
  {Z : W → Type v} [∀ i, CommGroup (Z i)] {I : W → Type t}
  {Y : W → Type w} [∀ i, AddCommGroup (Y i)]
  (n : W → ℕ) (L : ∀ i, (S i).IndexedOrbits (Z i) (I i) (Y i))
  (H : ∀ i, (L i).orbits.GeometricTest)

namespace DiscBranchCharts
variable {X δ a χ h P O q n L H} (D : DiscBranchCharts X δ a χ h P O q n L H)
  (s : Finset X.left) (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
  {rs : C.left.Opens} (he : E.IsGerbePresentation O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range ((away X (CommAlgCat.of k k) s hs).hom ≫ a.left) ⊆ rs)

local notation "δ₀" => fun x : s => δ x
local notation "q₀" => fun x : s => q (Subtype.mk x (hs x))
local notation "M₀" => SpringerAt (q := q) (O := O) s hs
local notation "A₀" => localLabel X R₀ δ a J
local notation "Y₀" => LoopSpringer X R₀ s δ₀ a χ h P q₀ O
local notation "h₀" => regular_off (δ := δ) (s := s) (hs := hs) hi
local notation "D₀" => splitting E D s hs he hu hi

variable [IsIntegral X.left] [IsSeparated X.hom] [NoetherianSpace X.left]
local notation "J₀" => Grp.X (CommGroupScheme.toGrp (centralizer X J a))
local notation "Γ₀" => (genericTest X ⟶ J₀)
local notation "I₀" => unit X R₀ a J
local notation "π₀" => principalLabels X δ a χ h P E
local notation "σ₀" => principalPairAction X δ a χ h P E s q₀ O
local notation "e₀" => coordinates E D s hs he hu hi

/-- A centralizer adele evaluates in each branch to a translation representing
that closed point's principal class of the rational centralizer element. -/
def MatchesPrincipal (j : (cycleFamily n L).center) (g : Γ₀) : Prop :=
  ∀ x : X₀, (D.chart x).Represents E
    ((L (D.index x).1).orbits.embed (j (D.index x).1 (D.index x).2)) (π₀ g x)

theorem coordinates_translate (j : (cycleFamily n L).center) (g : Γ₀)
    (hj : D.MatchesPrincipal E j g) (z : IntegralCosets n L H) :
    e₀ (translateIntegral n L H j z) = (σ₀).smul g (e₀ z) := by
  let m := fun (x : s) (y : M₀ x) =>
    (sectionAction (k := K₀ x) (A := selfTest (K₀ x)) (d := d₀ x) E P (q₀ x) O).smul (π₀ g x) y
  refine pairEquiv_translate n L H (D₀) j m (awayPart X δ a s I₀ g) ?_ ?_ z
  · intro x y
    exact (D.chart ⟨x,hs x⟩).marked_translate E _ _ (hj ⟨x,hs x⟩) y _ rfl
  · intro x h' hx y
    rw [awayPart_apply X δ a s I₀ g x hx]
    exact (D.chart ⟨x,h'⟩).unmarked_translate E he hu (h₀ x hx) _ _ (hj ⟨x,h'⟩) y _ rfl

variable {A : FrobeniusCentralizer (cycleFamily n L).center}
  (F : (geometricProduct S n).GeometricCut A (cycleFamily n L).embed)
  (cut : ObjectProperty (HiggsFiber X a χ h))

local notation "R₁" => RetainedPairs X δ a χ h P E s hs q₀ O cut
local notation "p₀" => loopProductMap X R₀ s δ₀ hs a χ h P E q₀ O
local notation "b₀" => realizeAway X δ a χ h P E s

/-- The object property pulled back along the assembly of a pair. -/
def pairCut (z : Y₀ × awayClasses s A₀) : Prop :=
  cut ((p₀).obj (z.1, (b₀ z.2).torsor))

local notation "c₀" => pairCut E (q := q) (O := O) s hs cut

/-- Agreement of the geometric cut with the assembled object condition on
integral cosets, including exclusion of all nonintegral cosets. -/
def MatchesCut : Prop := ∀ x, F.keep x ↔
  ∃ hx : (cycleFamily n L).geometricIntegral (cycleFamilyTest n L H) x, c₀ (e₀ ⟨x,hx⟩)

variable (hc : D.MatchesCut E s hs he hu hi F cut)

/-- Restriction of closed-disc coordinates to matching cuts. -/
def retainedEquiv : F.Point ≃ R₁ := cutPairEquiv n L H (D₀) F (c₀) hc

local notation "e₁" => retainedEquiv E D s hs he hu hi F cut hc

variable {T' U : Over X.left} {π : T' ⟶ C}
  {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [Surjective (π.left ∣_ rs)] [Surjective U.hom] (B : RegularTorusChart rs π U J M)
  [cut.IsClosedUnderIsomorphisms]

local notation "α₀" => retainedAction X δ a χ h P E s hs q₀ O he hu hi B cut

theorem retainedEquiv_translate (j : A.Principal) (g : Γ₀)
    (hj : D.MatchesPrincipal E j.val.val g) (z : F.Point) :
    e₁ (j • z) = (α₀).smul g (e₁ z) := by
  apply Subtype.ext
  exact D.coordinates_translate E s hs he hu hi j.val.val g hj ⟨z.val, ((hc z.val).mp z.retained).choose⟩

end DiscBranchCharts
end Langlands.Ngo.Hitchin.DiscProduct
