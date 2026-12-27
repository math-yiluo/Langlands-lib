import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCarrying
import Langlands.Endoscopy.GenericIntertwining.LiftScalar

/-! # Normalized left translation on smooth induced sections over ℝ and ℂ -/

noncomputable section
set_option autoImplicit false

universe u v h i r t x d

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive LiftScalar

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q S : ParabolicPair R}

namespace WeylLift

/-- The normalized left translation `ℓ(w, σ_ν) = κ • L(w̃)`. In the Library's
right-equivariant model `L(w̃)` is `WeylLift.left`, `F ↦ (g ↦ F (g * w̃))`. -/
def normalizedLeft (w : WeylLift P Q) (σ : HilbertRepresentation.{v,h} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) (hw : w.Carries) (κ : ℂ) : w.Operator σ ν :=
  κ • w.left σ ν hw

theorem normalizedLeft_apply (w : WeylLift P Q)
    (σ : HilbertRepresentation.{v,h} P.zeroLeviSubgroup) (ν : P.ComplexDual) (hw : w.Carries)
    (κ : ℂ) (F : P.normalizedInductionSmooth σ ν) (g : G) :
    (w.normalizedLeft σ ν hw κ F).val g = κ • F.val (g * w.rep) :=
  rfl

end WeylLift

variable {a : WeylLift P Q} {b : WeylLift Q S} {w : WeylLift P S}

/-- The representations `b.act (a.act σ)` and `w.act σ` of the target zero Levi
have the same action. For a `Product a b w` this holds when the representative
correction `z` acts on `σ` by a scalar. -/
def SameAction (a : WeylLift P Q) (b : WeylLift Q S) (w : WeylLift P S)
    (σ : HilbertRepresentation.{v,h} P.zeroLeviSubgroup) : Prop :=
  ∀ m : S.zeroLeviSubgroup, σ.action (a.levi (b.levi m)) = σ.action (w.levi m)

namespace Product

variable (p : Product a b w) (σ : HilbertRepresentation.{v,h} P.zeroLeviSubgroup)
  (ν : P.ComplexDual)

include p in
private theorem cast_mem (hσ : SameAction a b w σ)
    (F : S.normalizedInductionSmooth (b.act (a.act σ)) (b.parameter (a.parameter ν))) :
    F.val ∈ S.normalizedInductionSmooth (w.act σ) (w.parameter ν) := by
  refine ⟨F.property.1, ?_⟩
  intro g m X n
  rw [F.property.2]
  have he : w.parameter ν X = b.parameter (a.parameter ν) X := congrArg ν (p.split_eq X)
  rw [he]
  congr 1
  exact congrArg (fun L => L (F.val g)) (hσ (S.coverMIdHom m⁻¹))

/-- The identification of the two targets by the identity on sections, when
`b.act (a.act σ)` and `w.act σ` have the same action. -/
def cast (hσ : SameAction a b w σ) :
    (Ind S (b.act (a.act σ)) (b.parameter (a.parameter ν))).IntertwiningMap
      (Ind S (w.act σ) (w.parameter ν)) where
  toLinearMap :=
    { toFun := fun F => ⟨F.val, p.cast_mem σ ν hσ F⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  isIntertwining' _ := rfl

theorem cast_apply (hσ : SameAction a b w σ)
    (F : S.normalizedInductionSmooth (b.act (a.act σ)) (b.parameter (a.parameter ν))) (g : G) :
    (p.cast σ ν hσ F).val g = F.val g :=
  rfl

/-- The cocycle relation `ℓ(w₂w₁, σ_ν) = ℓ(w₂, w₁σ_ν) ∘ ℓ(w₁, σ_ν)` of AGIKMS,
Lemma A.6.1. The transported actions agree and `cast` identifies the targets
by the identity on sections. -/
def LeftCocycle (ha : a.Carries) (hb : b.Carries) (hw : w.Carries) (κ₁ κ₂ κ : ℂ) : Prop :=
  ∃ hσ : SameAction a b w σ,
    w.normalizedLeft σ ν hw κ = (p.cast σ ν hσ).comp
      ((b.normalizedLeft (a.act σ) (a.parameter ν) hb κ₂).comp (a.normalizedLeft σ ν ha κ₁))

end Product

end SmoothModel

open Langlands.RealReductive LiftScalar SmoothModel

/-- Conditional form of the left translation identity in AGIKMS, Lemma A.6.1,
on smooth induced sections of a real reductive group. The scalar inputs are
those of `LiftScalar`. The map `e` lands in the source zero Levi; it models the
evaluation of the split central cocharacters at `-1`. -/
def ArchimedeanLeftCocycleStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} {P Q S : ParabolicPair R}
    {a : WeylLift P Q} {b : WeylLift Q S} {w : WeylLift P S} (p : Product a b w)
    (ha : a.Carries) (hb : b.Carries) (hw : w.Carries)
    (σ : HilbertRepresentation.{v,h} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    {I : Type i} {Rr : Type r} {T : Type t} {X : Type x} {W : Type d}
    [AddCommGroup I] [DecidableEq I] [AddCommGroup Rr] [DecidableEq Rr]
    [AddCommGroup T] [AddCommGroup X] [AddCommGroup W]
    (A : Factors I Rr W) (C : Comparison I T X W) (e : X → P.zeroLeviSubgroup),
    Compatible A C → p.z⁻¹ = e C.x →
    (∀ (y : X) (v : σ.Space), σ.action (e y) v = ((C.character y).toMul : ℂ) • v) →
    p.LeftCocycle σ ν ha hb hw A.first A.second A.direct

end Langlands.Endoscopy.GenericIntertwining
