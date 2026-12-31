import Langlands.Ngo.Hitchin.SpringerBounds
import Langlands.Ngo.Hitchin.LoopRepresentatives

/-! # Simultaneous bounds at all marked discs -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open DiscLoop FamilyDisc

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

section
variable {B : Scheme.{u}} {I : Type v} (U : I → Over B)

/-- A proper scheme with projections simultaneously realizing tuples of maps. -/
structure ProperTuple where
  scheme : Over B
  proper : IsProper scheme.hom
  proj : ∀ i, scheme ⟶ U i
  lift : ∀ (T : Over B) (a : ∀ i, T ⟶ U i), ∃ g : T ⟶ scheme, ∀ i, g ≫ proj i = a i

private theorem partial_tuple (hu : ∀ i, IsProper (U i).hom) (s : Finset I) :
    ∃ (W : Over B) (p : ∀ i ∈ s, W ⟶ U i), IsProper W.hom ∧
      ∀ (T : Over B) (a : ∀ i, T ⟶ U i), ∃ g : T ⟶ W, ∀ i, ∀ h : i ∈ s, g ≫ p i h = a i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Over.mk (𝟙 B), fun i hi => (Finset.notMem_empty i hi).elim,
      inferInstanceAs (IsProper (𝟙 B)), fun T _ => ⟨Over.homMk T.hom (Category.comp_id _), ?_⟩⟩
    exact fun i hi => (Finset.notMem_empty i hi).elim
  | @insert i s hi ih =>
    obtain ⟨W, p, hp, h⟩ := ih
    let V := familyProduct W (U i)
    let l : V ⟶ W := Over.homMk (pullback.fst W.hom (U i).hom) pullback.condition
    let r : V ⟶ U i := Over.homMk (pullback.snd W.hom (U i).hom) rfl
    let q : ∀ j ∈ insert i s, V ⟶ U j := fun j hj =>
      if e : j = i then e.symm ▸ r else l ≫ p j ((Finset.mem_insert.mp hj).resolve_left e)
    refine ⟨V, q, ?_, fun T a => ?_⟩
    · have := hu i
      change IsProper (pullback.snd W.hom (U i).hom ≫ (U i).hom)
      infer_instance
    · obtain ⟨g, hg⟩ := h T a
      let m := pairPoint W (U i) g (a i)
      have ml : m ≫ l = g := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
      have mr : m ≫ r = a i := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
      refine ⟨m, fun j hj => ?_⟩
      by_cases e : j = i
      · subst j
        simpa only [q, dite_eq_left rfl] using mr
      · unfold q
        rw [dite_eq_right e, ← Category.assoc, ml, hg]

/-- Iterated fibre products over the base, including the empty product. -/
def properTuple [Finite I] (hu : ∀ i, IsProper (U i).hom) : ProperTuple U := by
  classical
  let := Fintype.ofFinite I
  apply Classical.choice
  obtain ⟨W, p, hp, h⟩ := partial_tuple U hu Finset.univ
  refine ⟨⟨W, hp, fun i => p i (Finset.mem_univ _), ?_⟩⟩
  intro T a
  obtain ⟨g, hg⟩ := h T a
  exact ⟨g, fun i => hg i _⟩
end

namespace LocalBound
variable {K : Type u} [Field K] {I : Type u} [Finite I]
  {L S : I → Type (u+1)} {act : ∀ i, L i → S i → S i} {H : ∀ i, Set (L i)}
  (D : ∀ i, LocalBound K (act i) (H i))

/-- Joint parameter scheme for all the local bounds. -/
def tuple : ProperTuple (fun i => (D i).scheme) := properTuple _ (fun i => (D i).proper)

/-- A tuple of translations acts coordinatewise. -/
def pi : LocalBound K (fun (z : ∀ i, L i) (x : ∀ i, S i) i => act i (z i) (x i))
    {z | ∀ i, z i ∈ H i} where
  scheme := (tuple D).scheme
  proper := (tuple D).proper
  point a i := (D i).point (a ≫ (tuple D).proj i)
  truncation := {x | ∀ i, x i ∈ (D i).truncation}
  truncate x := by
    choose z hz using fun i => (D i).truncate (x i)
    exact ⟨z, hz⟩
  bounded w hw y hy := by
    choose a ha using fun i => (D i).bounded (w i) (hw i) (y i) (hy i)
    obtain ⟨g, hg⟩ := (tuple D).lift _ a
    refine ⟨g, funext fun i => ?_⟩
    exact (congrArg (D i).point (hg i)).trans (ha i)
end LocalBound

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

/-- The component action in `loopSmul` at a single mark. -/
abbrev actionAt (x : s) :=
  (sectionAction (k := CommRingCat.of (atPoint X x R₀))
    (A := selfTest (CommRingCat.of (atPoint X x R₀)))
    (d := FamilyDisc.discMap X x R₀ (δ x)) E P (q x) O).smul

local notation "a₀" => actionAt X Ω s δ a χ h P E q O

/-- An allowed set of global adjustments can be correlated across discs.
At each mark it suffices to control its projection. -/
def LoopBounds.ofLocal (H : Set L₀)
    (D : ∀ x : s, LocalBound Ω (a₀ x) ((fun z : L₀ => z x) '' H))
    (Z : Over (Spec (CommRingCat.of Ω))) (hp : IsProper Z.hom)
    (v : (t₀ ⟶ Z) → Picard X J a)
    (hv : ∀ B : Picard X J a, ∃ w ∈ H, ∃ j,
      Nonempty ((HiggsFiber.productTorsor (v j) (g₀ w)).Q ≅ B)) :
    LoopBounds X Ω s δ hs a χ h P E q O where
  localScheme := (LocalBound.pi D).scheme
  properLocal := (LocalBound.pi D).proper
  globalScheme := Z
  properGlobal := hp
  localPoint := (LocalBound.pi D).point
  globalPoint := v
  truncation := (LocalBound.pi D).truncation
  translations := H
  truncate := (LocalBound.pi D).truncate
  adjust := hv
  bounded w hw := (LocalBound.pi D).bounded w (fun _ => ⟨w, hw, rfl⟩)

end Langlands.Ngo.Hitchin.DiscProduct
