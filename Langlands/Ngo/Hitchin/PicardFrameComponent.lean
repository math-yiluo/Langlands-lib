import Langlands.Ngo.Hitchin.PicardFrameLoops

/-! # Restricting a Picard frame to a single puncture -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc DiscLoop

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

section
variable {Y : Scheme.{u}} {K : GroupScheme Y} {I : FppfTorsor K}
  (U : Over Y) [Flat ((baseChange U.hom).obj K).X.hom]
  [LocallyOfFinitePresentation ((baseChange U.hom).obj K).X.hom]
  (v : Over.mk (𝟙 U.left) ⟶ (I.pullback U.hom).X)
  (B : FppfTorsor K) (w : U ⟶ B.X)

theorem openFrameEquiv_eval :
    (v ≫ (openFrameEquiv (I := I) U v B w).iso.hom).left ≫
      pullback.fst B.X.hom U.hom = w.left := by
  let e : U ≅ (Over.map U.hom).obj (Over.mk (𝟙 U.left)) :=
    Over.isoMk (Iso.refl _) (by simp)
  let t := (Over.mapPullbackAdj U.hom).homEquiv (Over.mk (𝟙 U.left)) B.X
    (e.homFromEquiv w)
  let g : FppfTorsor.trivial ((baseChange U.hom).obj K) ⟶ I.pullback U.hom :=
    (I.pullback U.hom).ofSection v
  let f : FppfTorsor.trivial ((baseChange U.hom).obj K) ⟶ B.pullback U.hom :=
    (B.pullback U.hom).ofSection t
  have hc : g ≫ openFrameEquiv (I := I) U v B w = f := by
    change g ≫ inv g ≫ f = f
    rw [IsIso.hom_inv_id_assoc]
  have hv : v ≫ (openFrameEquiv (I := I) U v B w).iso.hom = t := by
    have hc' := congrArg (B.pullback U.hom).sectionOfHom hc
    change (1 : Over.mk (𝟙 U.left) ⟶ ((baseChange U.hom).obj K).X) ≫
      g.iso.hom ≫ (openFrameEquiv (I := I) U v B w).iso.hom = _ at hc'
    rw [← Category.assoc] at hc'
    exact (congrArg (· ≫ (openFrameEquiv (I := I) U v B w).iso.hom)
      ((I.pullback U.hom).trivializationEquiv.right_inv v).symm).trans
        (hc'.trans ((B.pullback U.hom).trivializationEquiv.right_inv t))
  rw [hv]
  exact (congrArg (fun f => f.left) (((Over.mapPullbackAdj U.hom).homEquiv
    (Over.mk (𝟙 U.left)) B.X).left_inv (e.homFromEquiv w))).trans (Category.id_comp _)

variable {U} {D V : Over Y} (i : V ⟶ U) (j : V ⟶ D)

/-- Pull a puncture point up to the disc restriction of the torsor. -/
def discFramePoint (y : V ⟶ B.X) : Over.mk j.left ⟶ (B.pullback D.hom).X :=
  Over.homMk (pullback.lift y.left j.left ((Over.w y).trans (Over.w j).symm))
    (pullback.lift_snd _ _ _)

theorem openFrameEquiv_point :
    DiscFrames.torsorPoint i j
      (DiscFrames.directTorsor i j B (openFrameEquiv (I := I) U v B w)) (toUnit _ ≫ v) =
      discFramePoint B j (i ≫ w) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have h := DiscFrames.directTorsor_point i j B (openFrameEquiv (I := I) U v B w)
      (toUnit _ ≫ v)
    have he := congrArg (fun f => f.left) h
    refine he.trans ?_
    change 𝟙 _ ≫ ((toUnit (Over.mk i.left) ≫ v) ≫
        (openFrameEquiv (I := I) U v B w).iso.hom).left ≫ pullback.fst B.X.hom U.hom =
      (discFramePoint B j (i ≫ w)).left ≫ pullback.fst B.X.hom D.hom
    rw [Category.id_comp, Category.assoc, Over.comp_left, Category.assoc,
      openFrameEquiv_eval U v B w]
    exact (pullback.lift_fst _ _ _).symm
  · exact (Over.w _).trans (Over.w _).symm
end

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (R : CommAlgCat.{u} k) (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test R)) {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ)
  (P : HiggsFiber X a χ h) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  (q : ReferenceSections X R s δ a χ h P) (O : V.left.Opens)
  (B : Picard X J a) (w : away X R s hs ⟶ B.X) (x : s)

local notation "H₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "U₀" => away X R s hs
local notation "I₀" => unit X R a J
local notation "K₀" => CommRingCat.of (atPoint X x R)
local notation "A₀" => selfTest K₀
local notation "d₀" => FamilyDisc.discMap X x R (δ x)
local notation "i₀" => punctureOpen X R s δ hs x
local notation "j₀" => punctureIn X R s δ x
local notation "v₀" => unitSection (J := J) X R s hs a

/-- The class on one disc, computed directly from a section on the puncture. -/
def discFrameClass (y : punctureAt X R s δ x ⟶ B.X) :
    Grassmannian (k := K₀) ((baseChange d₀).obj H₀) A₀ :=
  Quotient.mk _ (framed (Descent.pullbackComparison d₀ (discSpec A₀).hom d₀
    (selfTest_comp (k := K₀) d₀) H₀).symm (B.pullback d₀) (discFramePoint B j₀ y))

theorem frameLoops_apply :
    frameLoops X R s δ hs a χ h P E q O B w x =
      discFrameClass X R s δ a B x (i₀ ≫ w) := by
  have : IsAffineHom (H₀).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance
  have : Flat (H₀).X.hom := inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
  have : LocallyOfFinitePresentation (H₀).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom a.left))
  have : Flat ((baseChange (U₀).hom).obj H₀).X.hom :=
    inferInstanceAs (Flat (pullback.snd (H₀).X.hom (U₀).hom))
  have : LocallyOfFinitePresentation ((baseChange (U₀).hom).obj H₀).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd (H₀).X.hom (U₀).hom))
  let g := openFrameEquiv (I := I₀) U₀ v₀ B w
  let F := sectionPicard (k := K₀) (A := A₀) E P
    (selfTest_comp (k := K₀) d₀) (q x) O i₀ (I := I₀) v₀
  let t := torsorDisc (I := (I₀).pullback (U₀).hom) X R s δ hs B g x
  refine (Discrete.eq_of_hom (F.functor.map t.hom)).trans ?_
  unfold discFrameClass
  rw [← openFrameEquiv_point (I := I₀) v₀ B w i₀ j₀]
  rfl

end Langlands.Ngo.Hitchin.DiscProduct
