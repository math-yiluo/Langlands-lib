import Langlands.Geometry.Analytic.SemilinearAnalyticContinuity
import Langlands.Sheaf.Equivariant.TwistedOver

/-! # Lifts of semilinear analytic actions -/

noncomputable section

open CategoryTheory
open Langlands.Sheaf.Equivariant
open Langlands.Sheaf.Equivariant.TwistedOver

set_option autoImplicit false

universe u v z z'

namespace Langlands.Analytic.SpaceOverField

variable {X Y : SpaceOverField.{u, v}} {G : Type z} [Group G]
  {ρ : G →* Aut X}

/-- An action over the base, along an arbitrary homomorphism of acting groups,
acts on sections by the twisted arrows for the inverses of the group elements. -/
def twistedAction {H : Type z'} [Group H] {P : MorphismProperty SpaceOverField.{u, v}}
    {U : TwistedOver P ρ} (i : H →* G) (a : H →* Aut U.obj.left)
    (h : ∀ g : H, (a g).asIso.hom ≫ U.hom = U.hom ≫ (ρ (i g)).asIso.hom) :
    H →* (End U)ᵐᵒᵖ where
  toFun g := MulOpposite.op (End.of (TwistedOver.homMk (i g⁻¹) (a g⁻¹).asIso.hom (h g⁻¹)))
  map_one' := by
    apply MulOpposite.unop_injective
    apply End.ext
    refine hom_ext ?_ ?_
    · change i (1 : H)⁻¹ = 1
      rw [inv_one, map_one]
    · change (a 1⁻¹).asIso.hom = 𝟙 _
      rw [inv_one, map_one]
      rfl
  map_mul' g k := by
    apply MulOpposite.unop_injective
    apply End.ext
    refine hom_ext ?_ ?_
    · change i (g * k)⁻¹ = i k⁻¹ * i g⁻¹
      rw [mul_inv_rev, map_mul]
    · change (a (g * k)⁻¹).asIso.hom = (a g⁻¹).asIso.hom ≫ (a k⁻¹).asIso.hom
      rw [mul_inv_rev, map_mul]
      rfl

@[simp]
theorem twistedAction_left {H : Type z'} [Group H] {P : MorphismProperty SpaceOverField.{u, v}}
    {U : TwistedOver P ρ} (i : H →* G) (a : H →* Aut U.obj.left)
    (h : ∀ g : H, (a g).asIso.hom ≫ U.hom = U.hom ≫ (ρ (i g)).asIso.hom) (g : H) :
    (twistedAction i a h g).unop.asHom.left = (a g⁻¹).asIso.hom :=
  rfl

variable [TopologicalSpace G]

/-- A lift of the semilinear action to a test arrow, defined on an open subgroup. -/
structure SemilinearActionLift (ρ : G →* Aut X) (f : Y ⟶ X) where
  subgroup : OpenSubgroup G
  action : (subgroup : Subgroup G) →* Aut Y
  continuousAction : IsContinuousSemilinearAction action
  equivariant : ∀ g : (subgroup : Subgroup G),
    (action g).asIso.hom ≫ f = f ≫ (ρ g).asIso.hom

namespace SemilinearActionLift

variable {f : Y ⟶ X}

/-- Two lifts agree as varying-field automorphisms on a common open subgroup. -/
def AgreeOn (a b : SemilinearActionLift ρ f) (N : OpenSubgroup G) : Prop :=
  ∃ (ha : N ≤ a.subgroup) (hb : N ≤ b.subgroup),
    ∀ (g : G) (hg : g ∈ N), a.action ⟨g, ha hg⟩ = b.action ⟨g, hb hg⟩

/-- Restrict a lift to a smaller open subgroup. -/
def restrict (a : SemilinearActionLift ρ f) (N : OpenSubgroup G) (hN : N ≤ a.subgroup) :
    SemilinearActionLift ρ f where
  subgroup := N
  action := a.action.comp (Subgroup.inclusion hN)
  continuousAction U s ε hε := by
    let i := Subgroup.inclusion hN
    have h := a.continuousAction U s ε hε
    rw [← i.map_one] at h
    exact (continuous_inclusion hN).continuousAt.preimage_mem_nhds h
  equivariant g := a.equivariant (Subgroup.inclusion hN g)

/-- The lift acting on the test object in the twisted category. -/
def toTwistedAction {P : MorphismProperty SpaceOverField.{u, v}} {U : TwistedOver P ρ}
    (a : SemilinearActionLift ρ U.hom) : (a.subgroup : Subgroup G) →* (End U)ᵐᵒᵖ :=
  twistedAction (a.subgroup : Subgroup G).subtype a.action a.equivariant

/-- Agreement on an open subgroup preserves the discreteness of sections. -/
theorem isDiscreteSection_of_agreeOn {A : Type*} [Category A] {FA : A → A → Type*}
    {CA : A → Type*} [∀ M N, FunLike (FA M N) (CA M) (CA N)] [ConcreteCategory A FA]
    {P : MorphismProperty SpaceOverField.{u, v}} {U : TwistedOver P ρ}
    (F : (TwistedOver P ρ)ᵒᵖ ⥤ A) {a b : SemilinearActionLift ρ U.hom}
    {N : OpenSubgroup G} (h : a.AgreeOn b N) {s : ToType (F.obj (Opposite.op U))}
    (hs : IsDiscreteSection F a.toTwistedAction s) :
    IsDiscreteSection F b.toTwistedAction s := by
  obtain ⟨ha, hb, hab⟩ := h
  refine IsDiscreteSection.of_agree ha hb (fun g hg => ?_) hs
  apply MulOpposite.unop_injective
  apply End.ext
  refine hom_ext rfl ?_
  change (a.action ⟨g, ha hg⟩⁻¹).asIso.hom = (b.action ⟨g, hb hg⟩⁻¹).asIso.hom
  exact congrArg (fun σ => σ.asIso.hom) (hab g⁻¹ (inv_mem hg))

end SemilinearActionLift

/-- The local action system of semilinear lifts on the ordinary test objects
satisfying the geometric condition `Adm`. -/
def semilinearLiftSystem (P : MorphismProperty SpaceOverField.{u, v}) (ρ : G →* Aut X)
    (Adm : P.Over ⊤ X → Prop) : LocalActionSystem (TwistedOver P ρ) G where
  IsAdmissible U H a := Adm U.obj ∧ ∃ (l : SemilinearActionLift ρ U.hom)
    (hH : H ≤ l.subgroup), a = l.toTwistedAction.comp (Subgroup.inclusion hH)

/-- The admissible twisted actions project to the subgroup action on the base. -/
theorem isLiftSystem_semilinearLiftSystem (P : MorphismProperty SpaceOverField.{u, v})
    (ρ : G →* Aut X) (Adm : P.Over ⊤ X → Prop) :
    (semilinearLiftSystem P ρ Adm).IsLiftSystem := by
  rintro U H a ⟨-, l, hH, rfl⟩
  intro g
  rfl

end Langlands.Analytic.SpaceOverField
