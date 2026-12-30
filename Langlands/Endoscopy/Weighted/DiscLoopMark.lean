import Langlands.Endoscopy.Weighted.DiscOrbitCoordinates

/-! # Local Picard action and the mark off the modifying discs -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open TwistBaseChange DiscLoop FamilyDisc
open scoped HiggsPair
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 10000
attribute [local instance] TwistBaseChange.action

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test R)) {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left]
  (P : HiggsFiber X a χ h) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  (q : ReferenceSections X R s δ a χ h P) (O : V.left.Opens)

local notation "K₀" => fun x : s => CommRingCat.of (atPoint X x R)
local notation "d₀" => fun x : s => FamilyDisc.discMap X x R (δ x)
local notation "J₁" => fun x : s => Functor.obj (baseChange (d₀ x)) (CommGroupScheme.toGrp (centralizer X J a))
local notation "A₀" => fun x : s => selfTest (K₀ x)
local notation "L₀" => LoopPicard X R s δ a J
local notation "S₀" => LoopSpringer X R s δ a χ h P q O

@[instance_reducible] private def discGroupAt (x : s) :
    CommGroup (Grassmannian (k := K₀ x) (J₁ x) (A₀ x)) := by
  letI : IsCommMonObj (J₁ x).X :=
    inferInstanceAs (IsCommMonObj ((CommGroupScheme.baseChange (d₀ x)).obj (centralizer X J a)).X)
  letI : IsAffineHom (J₁ x).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ (d₀ x)
      (MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance)
  letI : Flat (J₁ x).X.hom :=
    inferInstanceAs (Flat (pullback.snd (pullback.snd J.X.hom a.left) (d₀ x)))
  letI : LocallyOfFinitePresentation (J₁ x).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd (pullback.snd J.X.hom a.left) (d₀ x)))
  exact Loop.Picard.commGroup (k := K₀ x) twistedTorsorStatement (J₁ x) (A₀ x)

/-- Multiplication of local modifications, component by component. -/
@[instance_reducible] def loopGroup : CommGroup L₀ :=
  @Pi.commGroup _ _ (discGroupAt (J := J) X R s δ a)

/-- The multiplication laws for the translating tuples in the arrow formula. -/
@[instance_reducible] def loopAction : letI := loopGroup (J := J) X R s δ a
    MulAction L₀ S₀ := by
  letI := loopGroup (J := J) X R s δ a
  refine { smul := loopSmul X R s δ a χ h P E q O, one_smul := ?_, mul_smul := ?_ }
  · intro z z' y
    funext x
    exact (sectionAction (k := K₀ x) (A := A₀ x) (d := d₀ x) E P (q x) O).mul_smul
      (z x) (z' x) (y x)
  · intro y
    funext x
    exact (sectionAction (k := K₀ x) (A := A₀ x) (d := d₀ x) E P (q x) O).one_smul (y x)

local notation "g₀" => loopGlue X R s δ hs a χ h P E q O
local notation "U₀" => away X R s hs

/-- The gluing frame evaluated at a section disjoint from the modifying discs. -/
def loopSection (x : test R ⟶ X) (j : markedTest X x ⟶ U₀) (z : L₀) :
    markedTest X x ⟶ (g₀ z).X := by
  let M := (loopPicardEquivalence X R s δ hs a χ h P E q O).inverse.obj ⟨z⟩
  let e := DiscFrames.glueFrame (torsors X R s δ hs a J) M
  let v : 𝟙_ (Over (U₀).left) ⟶ ((g₀ z).pullback (U₀).hom).X :=
    unitSection (J := J) X R s hs a ≫ e.inv.iso.hom
  let i : markedTest X x ⟶ (Over.map (U₀).hom).obj (𝟙_ (Over (U₀).left)) :=
    Over.homMk j.left (by change j.left ≫ 𝟙 _ ≫ (U₀).hom = _; rw [Category.id_comp, Over.w])
  exact i ≫ ((Over.mapPullbackAdj (U₀).hom).homEquiv _ (g₀ z).X).symm v

/-- Keep the marked frame on the torsor obtained from the modifying tuple. -/
def markedLoop (x : test R ⟶ X) (j : markedTest X x ⟶ U₀) (z : L₀) : rigidifiedPicard X J a x :=
  ⟨g₀ z,loopSection X R s δ hs a χ h P E q O x j z⟩

end Langlands.Ngo.Hitchin.DiscProduct
