import Langlands.Endoscopy.Weighted.DiscPunctureLoop
import Langlands.Endoscopy.Weighted.CurveFramePuncture
import Langlands.Ngo.Hitchin.PicardPrincipalLabels

/-! # Principal labels from the Laurent expansions of rational points -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc DiscLoop
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  [NoetherianSpace X.left] (δ : ∀ x : X.left, Coordinate X x)
  (x : X.left) (hx : IsClosed ({x} : Set X.left))

local notation "R₀" => CommAlgCat.of k k
local notation "Y₀" => curve X R₀
local notation "f₀" => Over.hom (family X (test R₀))
local notation "d₀" => FamilyDisc.discMap X x R₀ (δ x)
local notation "B₀" => CommRingCat.of (atPoint X x R₀)
local notation "T₀" => arcPuncture (k := B₀) d₀

private local instance : IsIso f₀ := by
  have : IsIso (test R₀).hom := by
    change IsIso (Spec.map (𝟙 (CommRingCat.of k)))
    infer_instance
  exact inferInstanceAs (IsIso (pullback.snd (test R₀).hom X.hom))

private local instance : IsIntegral (Y₀) := IsIntegral.of_isIso (inv f₀)

omit [IsAlgClosed k] [IsSeparated X.hom] in
include hx in
private theorem genericPoint_of_away (T : Over (curve X (CommAlgCat.of k k)))
    (hm : ∀ (s : Finset X.left) (hs : ∀ t : s, IsClosed ({t.val} : Set X.left)),
      x ∈ s → Nonempty (T ⟶ away X R₀ s hs))
    (z : T.left) : T.hom z = genericPoint (Y₀) := by
  refine (Specializes.antisymm ?_ (genericPoint_specializes _)).eq
  rw [specializes_iff_forall_open]
  intro U hU hη
  let V : (Y₀).Opens := ⟨U,hU⟩
  let p : genericTest X ⟶ Over.mk V.ι := Over.homMk (V.fromSpecStalkOfMem _ hη)
    (Scheme.Opens.fromSpecStalkOfMem_ι _ _ _)
  have : LocallyOfFiniteType (Over.mk V.ι).hom := inferInstanceAs (LocallyOfFiniteType V.ι)
  obtain ⟨s,hs,ht,w,-⟩ := exists_spreadAway X {x} (by simpa using hx) p
  obtain ⟨j⟩ := hm s ht (hs (by simp))
  let i := j ≫ w
  have hf : T.hom z ∈ Set.range V.ι := ⟨i.left z,
    congrArg (fun f : T.left ⟶ Y₀ => f z) (Over.w i)⟩
  rw [Scheme.Opens.range_ι] at hf
  exact hf

include hx in
theorem puncture_genericPoint (z : (T₀).left) : (T₀).hom z = genericPoint (Y₀) :=
  genericPoint_of_away X x hx T₀
    (fun s ht hxs => ⟨punctureOpen X R₀ s (fun t => δ t) ht ⟨x,hxs⟩⟩) z

/-- The field leg of the punctured disc at a closed geometric point. -/
def punctureGeneric (hx : IsClosed ({x} : Set X.left)) : T₀ ⟶ genericTest X := by
  have : NoetherianSpace (Y₀) := (f₀).isOpenEmbedding.isInducing.noetherianSpace
  exact Langlands.Endoscopy.Weighted.CurveFrame.stalkLift _ _ (puncture_genericPoint X δ x hx)

variable {C : Over X.left} (a : Parameter X C (test (CommAlgCat.of k k)))
  {J : CommGroupScheme C.left} [IsAffineHom J.X.hom] [Flat J.X.hom]
  [LocallyOfFinitePresentation J.X.hom] {G : GroupScheme X.left} {V : Over X.left}
  [b : ModObj G.X V] (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) (P : HiggsFiber X a χ h)
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  [IsAffineHom G.X.hom] [Smooth G.X.hom]

local notation "H₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "D₀" => Functor.obj (baseChange d₀) H₀
local notation "A₀" => selfTest B₀
local notation "I₀" => unit X R₀ a J
local notation "K₀" => (genericTest X ⟶ Grp.X H₀)

private local instance : Flat (H₀).X.hom := inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
private local instance : LocallyOfFinitePresentation (H₀).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom a.left))

/-- Read a loop of the centralizer as a label at the given point. -/
def localLoopLabel (z : (loop (k := B₀) D₀).obj A₀) : localLabel X R₀ δ a J x := by
  have : Flat (D₀).X.hom := inferInstanceAs (Flat (pullback.snd (H₀).X.hom d₀))
  have : LocallyOfFinitePresentation (D₀).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd (H₀).X.hom d₀))
  exact ofCoset (k := B₀) D₀ A₀ (QuotientGroup.mk z)

/-- Evaluate a rational point of the centralizer at the chosen puncture. -/
def principalLoop : K₀ →* (loop (k := B₀) D₀).obj A₀ :=
  MonoidHom.mk' (fun g => punctureLoop (k := B₀) H₀ d₀ (punctureGeneric X δ x hx ≫ g))
    (fun g j => by rw [MonObj.comp_mul, map_mul])

include hx in
theorem principalLabels_loop (g : K₀) :
    principalLabels X δ a χ h P E g x =
      localLoopLabel X δ x a (principalLoop X δ x hx a g) := by
  obtain ⟨s,hs,ht,w,hw⟩ := exists_spreadAway X {x} (by simpa using hx) g
  let y : s := ⟨x,hs (by simp)⟩
  rw [principalLabels_apply, ← hw, rationalLabels_open X δ a I₀ s ht w, frameFamily]
  refine (extendLabels_mem X R₀ s δ a (sectionLabels X R₀ s ht δ a I₀ w) y).trans ?_
  let i : T₀ ⟶ away X R₀ s ht := punctureOpen X R₀ s (fun t => δ t) ht y
  have e : punctureGeneric X δ x hx ≫ genericAway X s ht = i := away_hom_ext X R₀ s ht _ _
  refine (punctureLoop_class (k := B₀) H₀ d₀ (i ≫ w)).trans ?_
  change _ = localLoopLabel X δ x a (punctureLoop (k := B₀) H₀ d₀
    (punctureGeneric X δ x hx ≫ genericAway X s ht ≫ w))
  rw [← Category.assoc, e]
  rfl

end Langlands.Ngo.Hitchin.DiscProduct
