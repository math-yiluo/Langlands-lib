import Langlands.Ngo.Hitchin.DiscLoopProduct
import Langlands.Ngo.Hitchin.ProductComparison

/-! # Proper families from local and global bounds in the loop product -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry CategoryTheory.Limits Opposite
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.Stacks Langlands.AlgebraicGeometry.Stacks.PointGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc

section
variable {B : Scheme.{u}} (U V : Over B)

/-- A product over the base with its structure map displayed. -/
abbrev familyProduct : Over B := Over.mk (pullback.snd U.hom V.hom ≫ V.hom)

/-- Pair of points of two parameter schemes. -/
def pairPoint {T : Over B} (i : T ⟶ U) (j : T ⟶ V) : T ⟶ familyProduct U V :=
  Over.homMk (pullback.lift i.left j.left ((Over.w i).trans (Over.w j).symm))
    (by change _ ≫ pullback.snd _ _ ≫ _ = _; rw [pullback.lift_snd_assoc, Over.w])
end

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 3400000

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (Ω : Type u) [Field Ω] [Algebra k Ω]
  (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test (CommAlgCat.of k Ω))) {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [IsAffineHom χ.left]
  (P : HiggsFiber X a χ h) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)

attribute [local instance] TwistBaseChange.action


variable (q : ReferenceSections X (CommAlgCat.of k Ω) s δ a χ h P) (O : V.left.Opens)

local notation "R₀" => CommAlgCat.of k Ω
local notation "t₀" => Over.mk (𝟙 (Spec (CommRingCat.of Ω)))
local notation "S₀" => LoopSpringer X R₀ s δ a χ h P q O
local notation "L₀" => LoopPicard X R₀ s δ a J
local notation "s₀" => loopSmul X R₀ s δ a χ h P E q O
local notation "g₀" => loopGlue X R₀ s δ hs a χ h P E q O

/-- Local truncation and a proper family of Picard torsors modulo translations
which move that truncation into the proper local family. -/
structure LoopBounds where
  localScheme : Over (Spec (CommRingCat.of Ω))
  properLocal : IsProper localScheme.hom
  globalScheme : Over (Spec (CommRingCat.of Ω))
  properGlobal : IsProper globalScheme.hom
  localPoint : (t₀ ⟶ localScheme) → S₀
  globalPoint : (t₀ ⟶ globalScheme) → Picard X J a
  truncation : Set S₀
  translations : Set L₀
  truncate : ∀ x : S₀, ∃ z : L₀, s₀ z x ∈ truncation
  adjust : ∀ B : Picard X J a, ∃ w ∈ translations, ∃ j,
    Nonempty ((HiggsFiber.productTorsor (globalPoint j) (g₀ w)).Q ≅ B)
  bounded : ∀ w ∈ translations, ∀ y ∈ truncation, s₀ w y ∈ Set.range localPoint

namespace LoopBounds

variable {X Ω s δ hs a χ h P E q O} (D : LoopBounds X Ω s δ hs a χ h P E q O)
  {rs : C.left.Opens} (he : E.IsGerbePresentation O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range ((away X (CommAlgCat.of k Ω) s hs).hom ≫ a.left) ⊆ rs)

local notation "A₀" => loopDiagonal X R₀ s δ hs a χ h P E q O he hu hi

include D he hu hi in
/-- After first translating the Springer factor and then the Picard factor,
both coordinates can be represented on the two proper schemes. -/
theorem meets (x : S₀) (B : Picard X J a) :
    ∃ i j, (A₀).orbits.r (D.localPoint i, D.globalPoint j) (x, B) := by
  have : IsAffineHom (centralizer X J a).toGrp.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance
  have : Flat (centralizer X J a).toGrp.X.hom :=
    inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
  have : LocallyOfFinitePresentation (centralizer X J a).toGrp.X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom a.left))
  obtain ⟨z, hz⟩ := D.truncate x
  let L := g₀ z
  let e := tensorEquivalence L
  let B' := e.inverse.obj B
  have first := (loop_orbits_iff X R₀ s δ hs a χ h P E q O he hu hi x (s₀ z x) B B').mpr
    ⟨z, rfl, ⟨asIso ((tensorTorsors B' L).braiding (tensorTorsors L B')) ≪≫ e.counitIso.app B⟩⟩
  obtain ⟨w, hw, j, hj⟩ := D.adjust B'
  obtain ⟨i, hi'⟩ := D.bounded w hw _ hz
  have second := (loop_orbits_iff X R₀ s δ hs a χ h P E q O he hu hi (s₀ z x)
    (D.localPoint i) B' (D.globalPoint j)).mpr ⟨w, hi'.symm, hj⟩
  exact ⟨i, j, (A₀).orbits.iseqv.symm ((A₀).orbits.iseqv.trans first second)⟩

variable (ht : PunctureSections X (CommAlgCat.of k Ω) s δ a J)
  {F : LocallyDiscrete (Over (Spec (CommRingCat.of Ω)))ᵒᵖ ⥤ᵖ Cat.{u+1,u+1}}

local notation "b₀" => loopPresentation X R₀ s δ hs a χ h P E q O he hu hi ht

/-- Use the quotient family over the product of the two proper schemes. -/
def representatives (Q : (b₀).QuotientPoints F)
    (M : Obj F (familyProduct D.localScheme D.globalScheme))
    (hM : ∀ i j, Nonempty (pull (pairPoint _ _ i j) M ≅ Q.obj (D.localPoint i, D.globalPoint j))) :
    Q.Representatives where
  scheme := familyProduct D.localScheme D.globalScheme
  proper := by
    have := D.properLocal
    have := D.properGlobal
    change IsProper (pullback.snd D.localScheme.hom D.globalScheme.hom ≫ D.globalScheme.hom)
    infer_instance
  family := M
  meets x := by
    obtain ⟨i, j, h⟩ := D.meets he hu hi x.1 x.2
    exact ⟨(D.localPoint i, D.globalPoint j), pairPoint _ _ i j, h, hM i j⟩

end LoopBounds
end Langlands.Ngo.Hitchin.DiscProduct
