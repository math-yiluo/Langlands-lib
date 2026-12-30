import Langlands.Endoscopy.Weighted.DiscOrbitCoordinates
import Langlands.Ngo.Hitchin.PicardAwayLabels

/-! # Principal rational points and changes of the Picard coordinate -/

noncomputable section
universe u v w r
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

private def changeEquiv {K : Type u} {L : Type v} [Group L] {S : Type w} {Q : Type r}
    (π : K → L) (A D : L) (p : K → Prop) (hp : ∀ g, π g * A = D ↔ p g)
    (hq : Nonempty Q ↔ ∃ g, π g * A = D)
    (ek : ∀ g, S ≃ {j // π j = π g}) (eq : Q → (Q ≃ S)) : {g // p g} ≃ Q := by
  by_cases h : Nonempty Q
  · let g := (hq.mp h).choose
    have hg : π g * A = D := (hq.mp h).choose_spec
    refine (Equiv.subtypeEquivRight ?_).trans ((ek g).symm.trans (eq h.some).symm)
    intro j
    rw [← hp j, ← hg, mul_right_cancel_iff]
  · have : IsEmpty Q := not_nonempty_iff.mp h
    have : IsEmpty {g // p g} := ⟨fun g => h (hq.mpr ⟨g.val, (hp g.val).mpr g.property⟩)⟩
    exact Equiv.equivOfIsEmpty _ _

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
  {rs : C.left.Opens} (he : E.IsGerbePresentation O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range ((away X (CommAlgCat.of k k) s hs).hom ≫ a.left) ⊆ rs)
  (ht : PunctureSections X (CommAlgCat.of k k) s (fun x => δ x) a J)

attribute [local instance] TwistBaseChange.action
local notation "L₀" => orbitPresentation X R₀ s δ₀ hs a χ h P E q O he hu hi ht
local notation "b₀" => realizeAway X δ a χ h P E s
local notation "a₀" => awayPart X δ a s
local notation "m₀" => markedPart X δ a s
local notation "e₀" => extendLabels X R₀ s δ a
local notation "π₀" => principalLabels X δ a χ h P E
local notation "g₀" => loopGlue X R₀ s δ₀ hs a χ h P E q O

theorem orbit_change_labels (z : Z₀) (B D : Picard X J a)
    (p : genericTest X ⟶ B.X) (r : genericTest X ⟶ D.X) :
    Nonempty ((L₀).Change z B D) ↔ ∃ g : K₀,
      π₀ g * rationalLabels X δ a B p = rationalLabels X δ a D r * e₀ z := by
  let T := HiggsFiber.productTorsor D (g₀ z)
  let v := loopRationalFrame X δ a χ h P E s hs q O z
  rw [orbit_change_iff, Iso.nonempty_iso_symm,
    iso_iff_principalLabels X δ a χ h P E B T.Q p (lift r v ≫ T.q),
    rationalLabels_product, rationalLabels_loopRationalFrame]

theorem orbit_generate_frame (B : Picard X J a) (p : genericTest X ⟶ B.X) :
    ∃ (z : Z₀) (A : A₀), Nonempty ((L₀).Change z B (b₀ A).torsor) := by
  let A := a₀ B p
  refine ⟨m₀ B p, A, (orbit_change_labels X δ a χ h P E s hs q O he hu hi ht
    _ B _ p (b₀ A).frame).mpr ⟨1, ?_⟩⟩
  rw [map_one, one_mul, (b₀ A).labels]
  exact rationalLabels_split X δ a s B p

/-- Principal changes with specified marked and away behaviour correspond to the
changes of global torsor over the marked tuple. -/
def orbitPrincipalEquiv (z : Z₀) (A D : A₀) :
    {g : K₀ // m₀ I₀ g = z ∧ a₀ I₀ g * A = D} ≃
      (L₀).Change z (b₀ A).torsor (b₀ D).torsor := by
  refine changeEquiv (π₀) A.val (D.val * e₀ z) _
    (fun g => principalLabels_split_iff X δ a χ h P E s g z A D) ?_
    (principalLabelsFiber X δ a χ h P E)
    (orbitChangeSections X R₀ s δ₀ hs a χ h P E q O he hu hi ht z _ _)
  rw [orbit_change_labels X δ a χ h P E s hs q O he hu hi ht z _ _
    (b₀ A).frame (b₀ D).frame, (b₀ A).labels, (b₀ D).labels]

end Langlands.Ngo.Hitchin.DiscProduct
