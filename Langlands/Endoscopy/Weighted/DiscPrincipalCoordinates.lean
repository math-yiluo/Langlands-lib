import Langlands.Endoscopy.Weighted.DiscPrincipalAction

/-! # Principal coordinates of an isomorphism-closed part of a Higgs fibre -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (δ : ∀ x : X.left, Coordinate X x) {C : Over X.left}
  (a : Parameter X C (test (CommAlgCat.of k k))) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

local notation "R₀" => CommAlgCat.of k k

variable [NoetherianSpace X.left] {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) (P : HiggsFiber X a χ h)
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  [IsAffineHom G.X.hom] [Smooth G.X.hom]

attribute [local instance] rationalLabelGroup
local notation "H₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "J₀" => Grp.X (H₀)
local notation "I₀" => unit X R₀ a J
local notation "K₀" => (genericTest X ⟶ J₀)
variable (s : Finset X.left)
local notation "δ₀" => fun x : s => δ x
local notation "A₀" => (awayClasses s (localLabel X R₀ δ a J))
local notation "Z₀" => LoopPicard X R₀ s δ₀ a J

variable [IsAffineHom χ.left] (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
  (q : ReferenceSections X (CommAlgCat.of k k) s (fun x => δ x) a χ h P) (O : V.left.Opens)

local notation "a₀" => awayPart X δ a s
local notation "m₀" => markedPart X δ a s
local notation "Y₀" => LoopSpringer X R₀ s δ₀ a χ h P q O
variable {rs : C.left.Opens} (he : E.IsGerbePresentation O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range ((away X (CommAlgCat.of k k) s hs).hom ≫ a.left) ⊆ rs)
  {T U : Over X.left} {π : T ⟶ C}
  {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [Surjective (π.left ∣_ rs)] [Surjective U.hom] (H : RegularTorusChart rs π U J M)
  (cut : ObjectProperty (HiggsFiber X a χ h))

attribute [local instance] TwistBaseChange.action
local notation "t₀" => geometricPunctureSections X k s δ₀ hs a H hi
local notation "L₀" => orbitPresentation X R₀ s δ₀ hs a χ h P E q O he hu hi t₀
local notation "b₀" => realizeAway X δ a χ h P E s
local notation "σ₀" => principalPairAction X δ a χ h P E s q O
local notation "p₀" => loopProductMap X R₀ s δ₀ hs a χ h P E q O

/-- Retain precisely the pairs whose assembled Higgs object belongs to the cut. -/
abbrev RetainedPairs :=
  {m : Y₀ × A₀ // cut ((p₀).obj (m.1, (b₀ m.2).torsor))}

variable [cut.IsClosedUnderIsomorphisms]
local notation "W₀" => RetainedPairs X δ a χ h P E s hs q O cut

/-- An isomorphism-closed part of the fibre is stable under principal changes. -/
@[instance_reducible]
def retainedAction : MulAction K₀ W₀ where
  smul g m := ⟨(σ₀).smul g m.val, cut.prop_of_iso
    (principalPairIso X δ a χ h P E s hs q O he hu hi t₀ g m.val) m.property⟩
  one_smul m := Subtype.ext ((σ₀).one_smul m.val)
  mul_smul f g m := Subtype.ext ((σ₀).mul_smul f g m.val)

local notation "α₀" => retainedAction X δ a χ h P E s hs q O he hu hi H cut

/-- All Picard torsors admit the rational frame needed for generation, since the
parameter is regular off the marks and the generic point lies there. -/
theorem orbit_generate (B : Picard X J a) :
    ∃ (z : Z₀) (A : A₀), Nonempty ((L₀).Change z B (b₀ A).torsor) := by
  let y : (away X R₀ s hs).left := ⟨_, generic_mem_away X s hs⟩
  have ha : (a.left ⁻¹' (rs : Set C.left)).Nonempty :=
    ⟨(away X R₀ s hs).hom y, hi ⟨y, rfl⟩⟩
  exact orbit_generate_frame X δ a χ h P E s hs q O he hu hi t₀ B
    (picardGenericFrame X a H ha B)

/-- The marked Springer tuples and away classes give coordinates for the entire cut,
with principal changes accounting for the sets of arrows. -/
def principalCoordinates : letI := α₀
    (L₀).Coordinates cut K₀ W₀ A₀ := by
  letI := α₀
  exact {
    marks := fun m => m.val.1
    away := fun m => m.val.2
    separate := fun _ _ h₁ h₂ => Subtype.ext (Prod.ext h₁ h₂)
    torsor := fun A => (b₀ A).torsor
    retained := fun y A => by
      constructor
      · intro hy
        exact ⟨⟨(y, A), hy⟩, rfl, rfl⟩
      · rintro ⟨m, rfl, rfl⟩
        exact m.property
    generate := orbit_generate X δ a χ h P E s hs q O he hu hi H
    label := m₀ I₀
    shift := fun g A => a₀ I₀ g * A
    marks_smul := fun _ _ => rfl
    away_smul := fun _ _ => rfl
    principal := orbitPrincipalEquiv X δ a χ h P E s hs q O he hu hi t₀ }

end Langlands.Ngo.Hitchin.DiscProduct
