import Langlands.Ngo.Hitchin.ResidualFrames
import Langlands.Ngo.Hitchin.LoopRepresentatives

/-! # Geometric points and arrows in the residual product -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry CategoryTheory.Limits Opposite
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.Stacks Langlands.AlgebraicGeometry.Stacks.PointGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 3400000

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (Ω : Type u) [Field Ω] [Algebra k Ω]
  (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left)) {C : Over X.left}
  (a : Parameter X C (test (CommAlgCat.of k Ω)))
  {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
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

namespace LoopQuotient

variable {X Ω s δ hs a χ h P E q O}
  {B : ResidualProduct (Spec (CommRingCat.of Ω))}
  [Flat B.group.X.hom] [LocallyOfFinitePresentation B.group.X.hom]
  (D : LoopQuotient X (CommAlgCat.of k Ω) s δ a χ h P E q O B
    (Over.mk (𝟙 (Spec (CommRingCat.of Ω)))))
  (F : B.FrameModel (Over.mk (𝟙 (Spec (CommRingCat.of Ω)))) (centralizer X J a).toGrp)
  (gluing : ∀ l : LoopPicard X (CommAlgCat.of k Ω) s δ a J,
    Nonempty (F.obj (D.project l ≫ B.glue) ≅ loopGlue X (CommAlgCat.of k Ω) s δ hs a χ h P E q O l))

include gluing in
/-- Combine the lift of the local translator with the global frame comparison. -/
def residualArrows (x y : S₀) (Q Q' : Picard X J a) :
    LoopArrows X R₀ s δ hs a χ h P E q O x y Q Q' ≃
      (B.point (D.reduce x) (F.lift Q) ⟶ B.point (D.reduce y) (F.lift Q')) := by
  have : IsAffineHom (centralizer X J a).toGrp.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance
  have : Flat (centralizer X J a).toGrp.X.hom :=
    inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
  have : LocallyOfFinitePresentation (centralizer X J a).toGrp.X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom a.left))
  refine Equiv.trans ?_ (D.quotientArrows x y (F.lift Q) (F.lift Q'))
  exact Equiv.sigmaCongrRight fun l : {l : L₀ // s₀ l x = y} =>
    F.comparison Q Q' (g₀ l.val) (D.project l.val) (gluing l.val).some

variable [IsAlgClosed Ω] {rs : C.left.Opens} (he : E.IsGerbePresentation O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range ((away X (CommAlgCat.of k Ω) s hs).hom ≫ a.left) ⊆ rs)
  (ht : PunctureSections X (CommAlgCat.of k Ω) s δ a J)

local notation "b₀" => loopPresentation X R₀ s δ hs a χ h P E q O he hu hi ht

include gluing in
/-- Geometric objects of the residual stack, with their arrow sets computed
by the same labels as in the loop presentation of the Hitchin fibre. -/
def quotientPoints : (b₀).QuotientPoints B.quotient where
  obj x := B.point (D.reduce x.1) (F.lift x.2)
  arrows x y := D.residualArrows F gluing x.1 y.1 x.2 y.2
  cover M := by
    obtain ⟨y, z, ⟨e⟩⟩ := B.point_cover (𝟙 (Spec (CommRingCat.of Ω))) M
    obtain ⟨x, rfl⟩ := D.reduce_surjective y
    exact ⟨(x, F.obj z), ⟨F.liftPointIso _ _ ≪≫ e⟩⟩

end LoopQuotient
end Langlands.Ngo.Hitchin.DiscProduct
