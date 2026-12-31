import Langlands.Endoscopy.Weighted.ClosedDiscDiagram

/-! # Centralizer sections in closed-disc charts -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Langlands.Endoscopy.Weighted

namespace Langlands.GroupScheme.Loop.SpringerDatum.CentralizerFamily

variable {k : CommRingCat.{u}}
  {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))} {D : SpringerDatum G}
  {C : Over (Spec (CommRingCat.of (PowerSeries k)))} {χ : D.V ⟶ C}
  (F : D.CentralizerFamily J χ) (A : CommAlgCat.{u} k)

/-- The map of disc groups takes integral loops to integral loops. -/
theorem referenceLoop_integral (j : (loop J).obj A) (hj : j ∈ integral J A) :
    F.referenceLoop A j ∈ integral G A := by
  obtain ⟨p,rfl⟩ := hj
  let s := (positiveEquiv J A).symm p
  let f := ((baseChange (discSpec A).hom).map F.hom).hom.hom
  refine ⟨positiveEquiv G A (s ≫ f), ?_⟩
  have e : (loopEquiv J A).symm ((Loop.inclusion J).app A p) = toDisc _ ≫ s := by
    apply (loopEquiv J A).injective
    rw [MulEquiv.apply_symm_apply, restrict_positive]
    simp only [s, MulEquiv.apply_symm_apply]
  change _ = loopEquiv G A ((loopEquiv J A).symm ((Loop.inclusion J).app A p) ≫ f)
  rw [e, Category.assoc, restrict_positive]

end Langlands.GroupScheme.Loop.SpringerDatum.CentralizerFamily

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc DiscLoop TwistBaseChange HiggsFiber
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
attribute [local instance] TwistBaseChange.action rationalLabelGroup

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom]
  (δ : ∀ x : X.left, Coordinate X x) {C : Over X.left}
  (a : Parameter X C (test (CommAlgCat.of k k))) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) (P : HiggsFiber X a χ h)
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom χ.left]
  (x : BranchSplitting.Closed X.left)

local notation "R₀" => CommAlgCat.of k k
local notation "F₀" => atPoint X x R₀
local notation "K₀" => CommRingCat.of F₀
local notation "d₀" => FamilyDisc.discMap X x R₀ (δ x)
local notation "A₀" => selfTest K₀
local notation "G₁" => Functor.obj (baseChange d₀) (familyGroup X G (test R₀))
local notation "J₁" => Functor.obj (baseChange d₀) (CommGroupScheme.toGrp (centralizer X J a))

variable (q : 𝟙_ _ ⟶ (P.pair.bundle.pullback (FamilyDisc.discMap X x (CommAlgCat.of k k) (δ x))).X) (O : V.left.Opens)
  {T : Type v} [Group T]
local notation "r₀" => referenceField (k := K₀) P (d := d₀) q
local notation "D₀" => fixedDatum r₀ O
local notation "B₀" => fixedCentralizer E r₀ O

namespace ClosedDiscChart
variable {X δ a χ h P x q O} {U : Subgroup T} {keep : T ⧸ U → Prop}
  (B : ClosedDiscChart X δ a χ h P x q O U keep)

private local instance : Field F₀ := closedDiscField X x

local notation "H₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "Z₀" => arcPuncture (k := K₀) d₀

/-- Translate in the chart by a puncture section, evaluated at the reference field. -/
def translateSection : (Z₀ ⟶ (H₀).X) →* T :=
  B.toLoops.symm.toMonoidHom.comp <| ((B₀).referenceLoop A₀).comp
    (punctureLoop (k := K₀) H₀ d₀).toMonoidHom

section
omit [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom χ.left]

theorem toLoops_translateSection (j : Z₀ ⟶ (H₀).X) :
    B.toLoops (B.translateSection E j) =
      (B₀).referenceLoop A₀ (punctureLoop (k := K₀) H₀ d₀ j) :=
  B.toLoops.apply_symm_apply _

theorem translateSection_level (v : Over.mk d₀ ⟶ (H₀).X) :
    B.translateSection E (DiscLoop.inclusion A₀ d₀ ≫ v) ∈ U := by
  rw [← B.level, toLoops_translateSection]
  apply SpringerDatum.CentralizerFamily.referenceLoop_integral
  exact (punctureLoop_integral (k := K₀) H₀ d₀ _).mpr ⟨v, rfl⟩
end

omit [IsAffineHom J.X.hom] [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom χ.left] in
theorem represents_section (j : Z₀ ⟶ (H₀).X) :
    B.Represents E (B.translateSection E j)
      (localLoopLabel X δ x a (punctureLoop (k := K₀) H₀ d₀ j)) :=
  ⟨_, B.toLoops_translateSection E j, rfl⟩

variable [IsIntegral X.left] [IsSeparated X.hom] [NoetherianSpace X.left]
local notation "L₀" => closedDiagram X δ

omit [IsAffineHom χ.left] in
theorem represents_principal (g : genericTest X ⟶ (H₀).X) :
    B.Represents E (B.translateSection E ((L₀).field x ≫ g))
      (principalLabels X δ a χ h P E g x) := by
  rw [principalLabels_loop X δ x x.property a χ h P E]
  exact B.represents_section E _

end ClosedDiscChart
end Langlands.Ngo.Hitchin.DiscProduct
