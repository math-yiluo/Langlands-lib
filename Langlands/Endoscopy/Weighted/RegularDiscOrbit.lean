import Langlands.Endoscopy.Weighted.RegularLoopOrbit
import Langlands.Ngo.Hitchin.DiscSectionModel

/-! # The local Picard orbit of a regular characteristic arc -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme.SchemeAction.InvariantPullback
open CategoryTheory.Limits

namespace Langlands.Ngo.Hitchin
open TwistBaseChange
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

attribute [local instance] TwistBaseChange.action
namespace DiscLoop
open HiggsFiber

variable {k : CommRingCat.{u}} {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  {u : Spec (CommRingCat.of (PowerSeries k)) ⟶ (family X S).left}
  (r : 𝟙_ _ ⟶ (Over.pullback u).obj (fieldSpace a χ h)) (O : V.left.Opens)

local notation "Z₀" => fieldSpace a χ h
local notation "G₀" => familyGroup X G S
local notation "J₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "D₀" => fixedDatum r O
local notation "F₀" => fixedCentralizer E r O
local notation "J₁" => Functor.obj (baseChange u) J₀
local notation "G₁" => Functor.obj (baseChange u) G₀

variable {rs : C.left.Opens} (he : E.IsGerbePresentation O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range (u ≫ a.left) ⊆ rs)

include hu hi in
private theorem originalField_regular {W : Over (Spec (CommRingCat.of (PowerSeries k)))}
    (z : W ⟶ (Over.pullback u).obj Z₀) : Set.range (originalField h z).left ⊆ O := by
  rintro _ ⟨w, rfl⟩
  apply hu
  change χ.left ((originalField h z).left w) ∈ rs
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, originalField_char]
  exact hi ⟨W.hom w, rfl⟩

include hu hi in
theorem fixed_regular : (D₀).regular = ⊤ := by
  apply top_unique
  intro x _
  exact originalField_regular O hu hi (𝟙 ((Over.pullback u).obj Z₀)) ⟨x,rfl⟩

include he hu hi in
/-- Over a regular arc the centralizer of the fixed datum represents the
stabilizer of the reference section on every test. -/
theorem fixed_stabilizer : IsOrbitStabilizer (F₀).hom r := by
  constructor
  · constructor
    intro W i j e
    rw [fixedCentralizer_hom, fixedCentralizer_hom] at e
    have hf := congrArg (originalGroup G W u) e
    rw [fieldEvaluation_spec, fieldEvaluation_spec] at hf
    exact (baseChangePointsEquiv u J₀ W).injective
      ((baseChangePointsEquiv a.left J.toGrp _).injective
        (StabilizerEvaluation.IsRegularOn.injective he.band
          (originalField_regular O hu hi (toUnit W ≫ r)) _ _ hf))
  · intro W g
    constructor
    · intro hg
      let z := toUnit W ≫ r
      have hg' : SchemeAction.act (H := G) b (originalGroup G W u g) (originalField h z) =
          originalField h z := (originalField_smul g z).symm.trans (congrArg (originalField h) hg)
      obtain ⟨j, hj, _⟩ := he.band _ (originalField_regular O hu hi z) _
        (originalField_char z).symm _ hg'
      refine ⟨(baseChangePointsEquiv u J₀ W).symm ((baseChangePointsEquiv a.left J.toGrp _).symm j), ?_⟩
      rw [fixedCentralizer_hom]
      apply (originalGroup G W u).injective
      rw [fieldEvaluation_spec, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      exact hj
    · rintro ⟨j,rfl⟩
      exact (F₀).hom_fixes j

variable [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom χ.left]
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

local instance : Smooth (G₁).X.hom :=
  inferInstanceAs (Smooth (pullback.snd (pullback.snd G.X.hom (family X S).hom) u))
local instance : IsAffineHom (G₁).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ u
    (MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (family X S).hom inferInstance)
local instance : IsAffineHom (J₁).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ u
    (MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance)
local instance : Flat (J₁).X.hom :=
  inferInstanceAs (Flat (pullback.snd (pullback.snd J.X.hom a.left) u))
local instance : LocallyOfFinitePresentation (J₁).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd (pullback.snd J.X.hom a.left) u))
local instance : IsCommMonObj (J₁).X :=
  inferInstanceAs (IsCommMonObj ((CommGroupScheme.baseChange u).obj (centralizer X J a)).X)
local instance : IsSeparated (D₀).V.hom := by
  have : IsAffineHom (D₀).V.hom := MorphismProperty.pullback_snd (P := @IsAffineHom)
    (fieldSpace a χ h).hom u inferInstance
  infer_instance
local instance : IsSeparated (𝟙_ (Over (Spec (CommRingCat.of (PowerSeries k))))).hom :=
  inferInstanceAs (IsSeparated (𝟙 (Spec (CommRingCat.of (PowerSeries k)))))

/-- The whole local Springer fibre is a single free Picard orbit for a regular arc. -/
def fixedOrbit (A : CommAlgCat.{u} k) : Grassmannian J₁ A ≃ (D₀).fibre.toFunctor.obj A := by
  have : Smooth J.X.hom := he.smooth
  have : Smooth (J₁).X.hom :=
    inferInstanceAs (Smooth (pullback.snd (pullback.snd J.X.hom a.left) u))
  exact (F₀).fullOrbit (fieldConjugacy_of_gerbe h he hu hi) (fixed_stabilizer E r O he hu hi)
    (fixed_regular r O hu hi) A

local notation "e₀" => fixedOrbit E r O he hu hi

theorem fixedOrbit_unit (A : CommAlgCat.{u} k) :
    (e₀ A (Loop.Picard.unit J₁ A)).val = Loop.Picard.unit G₁ A := by
  have : Smooth J.X.hom := he.smooth
  have : Smooth (J₁).X.hom :=
    inferInstanceAs (Smooth (pullback.snd (pullback.snd J.X.hom a.left) u))
  exact (F₀).fullOrbit_unit (fieldConjugacy_of_gerbe h he hu hi)
    (fixed_stabilizer E r O he hu hi) (fixed_regular r O hu hi)

theorem fixedOrbit_mul (A : CommAlgCat.{u} k) (p q : Grassmannian J₁ A) :
    e₀ A (Loop.Picard.mul twistedTorsorStatement p q) =
      ((F₀).action Set.univ A).smul p (e₀ A q) := by
  have : Smooth J.X.hom := he.smooth
  have : Smooth (J₁).X.hom :=
    inferInstanceAs (Smooth (pullback.snd (pullback.snd J.X.hom a.left) u))
  exact (F₀).fullOrbit_mul (fieldConjugacy_of_gerbe h he hu hi)
    (fixed_stabilizer E r O he hu hi) (fixed_regular r O hu hi) p q

end DiscLoop
end Langlands.Ngo.Hitchin
