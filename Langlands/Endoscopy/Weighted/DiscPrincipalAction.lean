import Langlands.Endoscopy.Weighted.DiscPrincipalChanges

/-! # Principal action on marked Springer points and away Picard classes -/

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
open DiscLoop Langlands.GroupScheme.Loop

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
local notation "π₀" => principalLabels X δ a χ h P E
local notation "Y₀" => LoopSpringer X R₀ s δ₀ a χ h P q O
local notation "μ₀" => loopSmul X R₀ s δ₀ a χ h P E q O
local notation "k₀" => fun x : s => CommRingCat.of (atPoint X x R₀)
local notation "d₀" => fun x : s => FamilyDisc.discMap X x R₀ (δ x)

/-- Multiplicative translation factor on the unmarked classes. -/
def principalAway : K₀ →* A₀ :=
  MonoidHom.mk' (fun g => a₀ I₀ g) fun f g => by
    apply Subtype.ext
    funext x
    change (a₀ I₀ (f * g)).val x = (a₀ I₀ f).val x * (a₀ I₀ g).val x
    by_cases hx : x ∈ s
    · rw [(a₀ I₀ (f * g)).property.1 x hx, (a₀ I₀ f).property.1 x hx,
        (a₀ I₀ g).property.1 x hx, one_mul]
    · rw [awayPart_apply X δ a s _ _ _ hx, awayPart_apply X δ a s _ _ _ hx,
        awayPart_apply X δ a s _ _ _ hx]
      exact congrFun (map_mul (π₀) f g) x

/-- Translate marked Springer points by the marked components of the principal class. -/
@[instance_reducible]
def principalMarkedAction : MulAction K₀ Y₀ where
  smul g y := μ₀ (m₀ I₀ g) y
  one_smul y := by
    funext i
    let L := sectionAction (k := k₀ i) (A := selfTest (k₀ i)) (d := d₀ i) E P (q i) O
    change L.smul (π₀ 1 i) (y i) = y i
    rw [map_one]
    exact L.one_smul (y i)
  mul_smul f g y := by
    funext i
    let L := sectionAction (k := k₀ i) (A := selfTest (k₀ i)) (d := d₀ i) E P (q i) O
    change L.smul (π₀ (f * g) i) (y i) = L.smul (π₀ f i) (L.smul (π₀ g i) (y i))
    rw [map_mul, Pi.mul_apply]
    exact L.mul_smul _ _ _

local notation "ρ₀" => principalMarkedAction X δ a χ h P E s q O
local notation "τ₀" => principalAway X δ a χ h P E s

/-- The diagonal action of rational centralizer points. -/
@[instance_reducible]
def principalPairAction : MulAction K₀ (Y₀ × A₀) where
  smul g m := ((ρ₀).smul g m.1, τ₀ g * m.2)
  one_smul m := Prod.ext ((ρ₀).one_smul _) (by change τ₀ 1 * m.2 = m.2; rw [map_one, one_mul])
  mul_smul f g m := Prod.ext ((ρ₀).mul_smul _ _ _)
    (by change τ₀ (f * g) * m.2 = τ₀ f * (τ₀ g * m.2); rw [map_mul, mul_assoc])

variable {rs : C.left.Opens} (he : E.IsGerbePresentation O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range ((away X (CommAlgCat.of k k) s hs).hom ≫ a.left) ⊆ rs)
  (ht : PunctureSections X (CommAlgCat.of k k) s (fun x => δ x) a J)

attribute [local instance] TwistBaseChange.action
local notation "L₀" => orbitPresentation X R₀ s δ₀ hs a χ h P E q O he hu hi ht
local notation "b₀" => realizeAway X δ a χ h P E s
local notation "σ₀" => principalPairAction X δ a χ h P E s q O

/-- A principal move of a pair is realized by an isomorphism of the resulting Higgs objects. -/
def principalPairIso (g : K₀) (m : Y₀ × A₀) :
    (L₀).pair m.1 (b₀ m.2).torsor ≅
      (L₀).pair ((σ₀).smul g m).1 (b₀ ((σ₀).smul g m).2).torsor :=
  asIso ((L₀).arrows _ _ _ _ ⟨⟨m₀ I₀ g, rfl⟩,
    orbitPrincipalEquiv X δ a χ h P E s hs q O he hu hi ht _ _ _ ⟨g, rfl, rfl⟩⟩)

end Langlands.Ngo.Hitchin.DiscProduct
