import Langlands.Endoscopy.Weighted.DiscBranchAction
import Langlands.Endoscopy.Weighted.StackTwistClasses
import Langlands.Endoscopy.Weighted.TwistedActionPresentation

/-! # Coarse classes on a geometric adelic cut via closed discs -/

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
variable [IsIntegral X.left] [IsSeparated X.hom] [NoetherianSpace X.left]
local notation "J₀" => Grp.X (CommGroupScheme.toGrp (centralizer X J a))
local notation "Γ₀" => (genericTest X ⟶ J₀)
variable {A : FrobeniusCentralizer (cycleFamily n L).center}
  (F : (geometricProduct S n).GeometricCut A (cycleFamily n L).embed)
  (cut : ObjectProperty (HiggsFiber X a χ h))

local notation "R₁" => RetainedPairs X δ a χ h P E s hs q₀ O cut
variable (hc : D.MatchesCut E s hs he hu hi F cut)

local notation "e₁" => retainedEquiv E D s hs he hu hi F cut hc

variable {T' U : Over X.left} {π : T' ⟶ C}
  {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [Surjective (π.left ∣_ rs)] [Surjective U.hom] (B : RegularTorusChart rs π U J M)
  [cut.IsClosedUnderIsomorphisms]

local notation "α₀" => retainedAction X δ a χ h P E s hs q₀ O he hu hi B cut

variable (ρ : A.Principal ≃* (genericTest X ⟶ (centralizer X J a).toGrp.X))
  (hρ : ∀ j : A.Principal, D.MatchesPrincipal E j.val.val (ρ j))

local notation "C₀" => principalCoordinates X δ a χ h P E s hs q₀ O he hu hi B cut

include hρ in
/-- The two actions on retained points have equivalent action groupoids. -/
theorem principalPresentation : letI := α₀
    ActionPresentation ρ.toMonoidHom (e₁).toFun := by
  let _ := α₀
  have ha (j : A.Principal) (x : F.Point) : e₁ (j • x) = ρ j • e₁ x :=
    D.retainedEquiv_translate E s hs he hu hi F cut hc B j (ρ j) (hρ j) x
  refine ⟨ha, ?_, ?_⟩
  · intro y
    exact ⟨(e₁).symm y, 1, (one_smul _ _).trans ((e₁).apply_symm_apply y)⟩
  · intro x y g hxy
    refine ⟨ρ.symm g, ⟨ρ.apply_symm_apply g, (e₁).injective ?_⟩, ?_⟩
    · rw [ha, ρ.apply_symm_apply]
      exact hxy
    · intro j hj
      exact ρ.injective (hj.1.trans (ρ.apply_symm_apply g).symm)

local notation "P₀" => principalPresentation E D s hs he hu hi F cut hc B ρ hρ

/-- The Higgs object represented by a retained geometric coset. -/
def assembled (z : F.Point) : cut.FullSubcategory := by
  letI := α₀
  exact (C₀).object (e₁ z)

local notation "f₀" => assembled E D s hs he hu hi F cut hc B

/-- Individual arrow sets match, including the entire automorphism set of each object. -/
def arrowEquiv (x y : F.Groupoid) : (x ⟶ y) ≃ (f₀ x.back ⟶ f₀ y.back) := by
  letI := α₀
  let e := (P₀).equivalence
  exact (e.fullyFaithfulFunctor.homEquiv (X := x) (Y := y)).trans
    ((C₀).homEquiv (e.functor.obj x) (e.functor.obj y))

variable {N : Type*} (c : CoarseClasses cut.FullSubcategory N)

/-- Pull the coarse point classification of the Higgs cut back to the
principal action on retained geometric cosets. -/
def coarse : CoarseClasses F.Groupoid N := by
  letI := α₀
  exact ((C₀).coarse c).along (P₀).equivalence

local notation "c₀" => coarse E D s hs he hu hi F cut hc B ρ hρ c

theorem coarse_point (x : F.Groupoid) : (c₀).point x = c.point (f₀ x.back) := rfl

/-- Compatibility on assembled objects suffices for an endofunctor to induce
a prescribed map on the coarse points. -/
theorem coarse_map (R : F.Groupoid ⥤ F.Groupoid) (R' : cut.FullSubcategory ⥤ cut.FullSubcategory)
    (τ : N → N) (hτ : ∀ y, c.point (R'.obj y) = τ (c.point y))
    (hR : ∀ x : F.Groupoid, Nonempty (f₀ (R.obj x).back ≅ R'.obj (f₀ x.back))) (x : F.Groupoid) :
    (c₀).point (R.obj x) = τ ((c₀).point x) :=
  ((c.same _ _).mpr (hR x)).trans (hτ _)

end DiscBranchCharts
end Langlands.Ngo.Hitchin.DiscProduct
