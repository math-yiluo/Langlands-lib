import Langlands.Endoscopy.Weighted.ClosedDiscEmbedding
import Langlands.Endoscopy.Weighted.DiscBranchAction

/-! # The adelic action obtained by grouping closed-disc translations -/

noncomputable section
universe u v t w
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Langlands.Endoscopy.Weighted
open Filter

namespace Langlands.Endoscopy.Weighted.FrameDiagram
open LangSubgroup
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Y : Scheme.{u}} {M : Type u} (F : FrameDiagram Y M) (J : GroupScheme Y)
  {W : Type v} {T : W → Type v} [∀ i, Group (T i)]
  (S : ∀ i, LangSubgroup (T i)) (n : W → ℕ) (e : M ≃ Branch n)
  (f : ∀ m, (F.puncture m ⟶ J.X) →* T (e m).1)
  (hf : ∀ m (v : F.disc m ⟶ J.X), f m (F.incl m ≫ v) ∈ (S (e m).1).integral)

local notation "G₀" => Adeles (fun i => LangSubgroup.cycle (S i) (n i))

/-- Read a geometric adele at the branch indexed by a given puncture. -/
def atBranch (m : M) : G₀ →* T (e m).1 where
  toFun g := g (e m).1 (e m).2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem atBranch_ext {g h : G₀} (hgh : ∀ m, atBranch S n e m g = atBranch S n e m h) : g = h := by
  have he (b : Branch n) : g b.1 b.2 = h b.1 b.2 := by
    obtain ⟨m,rfl⟩ := e.surjective b
    exact hgh m
  exact RestrictedProduct.ext _ _ fun i => funext fun j => he ⟨i,j⟩

private def tuple (a : F.adelic J) : ∀ b : Branch n, T b.1 :=
  Equiv.piCongrLeft (fun b => T b.1) e (fun m => f m (a.val m))

private theorem tuple_apply (a : F.adelic J) (m : M) :
    tuple F J n e f a (e m) = f m (a.val m) := Equiv.piCongrLeft_apply_apply _ _ _ _

include hf in
private theorem tuple_restricted (a : F.adelic J) : ∀ᶠ i in cofinite,
    (fun j => tuple F J n e f a ⟨i,j⟩) ∈ ((S i).cycle (n i)).integral := by
  have h : ∀ᶠ m in cofinite, ∃ v : F.disc m ⟶ J.X, F.incl m ≫ v = a.val m := a.property
  filter_upwards [((eventually_cofinite.mp h).image (fun m => (e m).1)).eventually_cofinite_notMem]
    with i hi
  have hall (b : Branch n) (hb : b.1 = i) : tuple F J n e f a b ∈ (S b.1).integral := by
    obtain ⟨m,rfl⟩ := e.surjective b
    have hm : ∃ v : F.disc m ⟶ J.X, F.incl m ≫ v = a.val m := by
      by_contra hn
      exact hi ⟨m,hn,hb⟩
    obtain ⟨v,hv⟩ := hm
    rw [tuple_apply, ← hv]
    exact hf m v
  exact fun j => hall ⟨i,j⟩ rfl

/-- Assemble the images of puncture sections into cyclic tuples at the places. -/
def assemble : F.adelic J →* G₀ where
  toFun a := RestrictedProduct.mk (fun i j => tuple F J n e f a ⟨i,j⟩)
    (tuple_restricted F J S n e f hf a)
  map_one' := by
    apply atBranch_ext S n e
    intro m
    exact (tuple_apply F J n e f 1 m).trans (map_one (f m))
  map_mul' a b := by
    apply atBranch_ext S n e
    intro m
    rw [map_mul]
    change tuple F J n e f (a*b) (e m) = tuple F J n e f a (e m) * tuple F J n e f b (e m)
    rw [tuple_apply, tuple_apply, tuple_apply]
    exact map_mul (f m) _ _

theorem assemble_apply (a : F.adelic J) (m : M) :
    atBranch S n e m (F.assemble J S n e f hf a) = f m (a.val m) := tuple_apply F J n e f a m

end Langlands.Endoscopy.Weighted.FrameDiagram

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
  [IsAffineHom G.X.hom] [Smooth G.X.hom]
  (O : V.left.Opens)

local notation "X₀" => BranchSplitting.Closed X.left

variable (q : ClosedFrames X δ a χ h P)
  {W : Type v} {T : W → Type v} [∀ i, Group (T i)] {S : ∀ i, LangSubgroup (T i)}
  {Z : W → Type v} [∀ i, CommGroup (Z i)] {I : W → Type t}
  {Y : W → Type w} [∀ i, AddCommGroup (Y i)]
  (n : W → ℕ) (L : ∀ i, (S i).IndexedOrbits (Z i) (I i) (Y i))
  (H : ∀ i, (L i).orbits.GeometricTest)

namespace DiscBranchCharts
variable {X δ a χ h P O q n L H} (D : DiscBranchCharts X δ a χ h P O q n L H)
variable [IsIntegral X.left] [IsSeparated X.hom] [NoetherianSpace X.left]
local notation "J₀" => Grp.X (CommGroupScheme.toGrp (centralizer X J a))
local notation "Γ₀" => (genericTest X ⟶ J₀)
local notation "π₀" => principalLabels X δ a χ h P E

local notation "J₁" => CommGroupScheme.toGrp (centralizer X J a)
local notation "F₀" => closedDiagram X δ
local notation "G₀" => Adeles (fun i => LangSubgroup.cycle (S i) (n i))

/-- The restricted product of the reference translations in the closed-disc charts. -/
def translateAdeles : (F₀).adelic J₁ →* G₀ :=
  (F₀).assemble J₁ S n D.index (fun x => (D.chart x).translateSection E)
    (fun x => (D.chart x).translateSection_level E)

omit [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  [IsAffineHom G.X.hom] [Smooth G.X.hom] in
theorem translateAdeles_apply (j : (F₀).adelic J₁) (x : X₀) :
    D.translateAdeles E j (D.index x).1 (D.index x).2 =
      (D.chart x).translateSection E (j.val x) :=
  FrameDiagram.assemble_apply F₀ J₁ S n D.index (fun y => (D.chart y).translateSection E)
    (fun y => (D.chart y).translateSection_level E) j x

private local instance : LocallyOfFiniteType (J₁).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (pullback.snd J.X.hom a.left))

/-- The principal homomorphism in the ambient product of the local groups. -/
def principalTranslation : Γ₀ →* G₀ :=
  (D.translateAdeles E).comp (closedDiagram.principal X δ J₁)

omit [IsAffineHom J.X.hom] [Flat J.X.hom]
  [IsAffineHom G.X.hom] [Smooth G.X.hom] in
theorem principalTranslation_apply (g : Γ₀) (x : X₀) :
    D.principalTranslation E g (D.index x).1 (D.index x).2 =
      (D.chart x).translateSection E ((F₀).field x ≫ g) :=
  D.translateAdeles_apply E _ x

theorem matchesPrincipal_of_embed (j : (cycleFamily n L).center) (g : Γ₀)
    (hj : (cycleFamily n L).embed j = D.principalTranslation E g) :
    D.MatchesPrincipal E j g := by
  intro x
  change (D.chart x).Represents E ((cycleFamily n L).embed j (D.index x).1 (D.index x).2)
    (π₀ g x)
  rw [hj, principalTranslation_apply]
  exact (D.chart x).represents_principal E g

end DiscBranchCharts
end Langlands.Ngo.Hitchin.DiscProduct
