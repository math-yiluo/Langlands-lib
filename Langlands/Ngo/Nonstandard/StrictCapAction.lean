import Langlands.Ngo.Nonstandard.CapFiberTensor
import Langlands.Ngo.Nonstandard.EquivariantCaps
import Langlands.Ngo.Support.CapPullback
import WeilConjectures.Tactic.ExactModProofs

/-! # Local realization of the cap action from ordinary pairings -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open CategoryTheory MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor DirectSum

namespace Langlands.Ngo.Nonstandard.derivedCap
open Geometry.Perverse Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal capPullMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    [TopologicalSpace.NoetherianSpace Y] {x : X} {y : Y} {H A : Db ℓ X}

/-- Compare pullback of an ordinary cohomology sheaf with ordinary cohomology
of the derived pullback. -/
def pullOrdinary (g : Y ⟶ X) (B : Db ℓ X) (m : ℤ) :
    (upperStar (Profinite.padicAlgClRingObj ℓ) g).obj ((ordinary ℓ X m).obj B) ⟶
      (ordinary ℓ Y m).obj ((pull ℓ g).obj B) :=
  (leftDerivedUpperStarHomologyIso (Profinite.padicAlgClRingObj ℓ) g m).hom.app B.obj

/-- The square of ordinary pairings for the pulled action. -/
def PreservesPairing {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]
    {H A : Db ℓ X} (g : Y ⟶ X) (c : H ⊗ A ⟶ A) : Prop :=
  let F := upperStar (Profinite.padicAlgClRingObj ℓ) g
  ∀ m : ℤ, (pullOrdinary g H (-1) ⊗ₘ pullOrdinary g A m) ≫
      capCohomology (pullCapAction ℓ g c) m =
    Functor.LaxMonoidal.μ F ((ordinary ℓ X (-1)).obj H) ((ordinary ℓ X m).obj A) ≫
      F.map (capCohomology c m) ≫ pullOrdinary g A (m - 1)

section Comparison
variable (g : Y ⟶ X)
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y) (c : H ⊗ A ⟶ A)
    (ht : capSections.PreservesTensors θ) (hc : PreservesPairing g c)

include ht hc in
theorem pull_value (v : stalkSpace ℓ H x (-1)) (m : ℤ) (w : stalkSpace ℓ A x m) :
    capSections.value y (capCohomology (pullCapAction ℓ g c) m)
      ((compareStalk ℓ g θ (-1)).hom.app H v) ((compareStalk ℓ g θ m).hom.app A w) =
    (compareStalk ℓ g θ (m - 1)).hom.app A (capSections.value x (capCohomology c m) v w) :=
  ht.transport (pullOrdinary g H (-1)) (pullOrdinary g A m) (pullOrdinary g A (m - 1)) (hc m) v w

omit [TopologicalSpace.NoetherianSpace X] in
private theorem localCapMap_eq (f : (pull ℓ g).obj A ⟶ ((pull ℓ g).obj A) ⟦(-1 : ℤ)⟧)
    (m : ℤ) (w : stalkSpace ℓ A x m) (z : stalkSpace ℓ A x (m - 1))
    (h : ((stalk ℓ Y y m).map f ≫ (capStalkShift ℓ y m).hom.app ((pull ℓ g).obj A))
      ((compareStalk ℓ g θ m).hom.app A w) = (compareStalk ℓ g θ (m - 1)).hom.app A z) :
    z = localCapMap ℓ g θ A f m w := by
  have e := ConcreteCategory.congr_hom ((compareStalk ℓ g θ (m - 1)).hom_inv_id_app A) z
  exact e.symm.trans (congrArg ((compareStalk ℓ g θ (m - 1)).inv.app A) h.symm)

include ht hc in
/-- A local shifted unit map realizing a given stalk class realizes the corresponding
operator in every degree, with the exact two comparisons used by `localCapMap`. -/
theorem local_of (v : stalkSpace ℓ H x (-1))
    (a : (𝟙_ (Db ℓ Y)) ⟦(1 : ℤ)⟧ ⟶ (pull ℓ g).obj H)
    (ha : capClassValue ℓ Y y ((pull ℓ g).obj H) a = (compareStalk ℓ g θ (-1)).hom.app H v)
    (m : ℤ) (w : stalkSpace ℓ A x m) :
    derivedCap c x v (DirectSum.of (stalkSpace ℓ A x) m w) =
      DirectSum.of (stalkSpace ℓ A x) (m - 1)
        (localCapMap ℓ g θ A (capGenerator ℓ (pullCapAction ℓ g c) a) m w) := by
  have e := pull_value g θ c ht hc v m w
  rw [← ha] at e
  have h := (value_class (pullCapAction ℓ g c) y a m
    ((compareStalk ℓ g θ m).hom.app A w)).symm.trans e
  exact (value_of c x v m w).trans (congrArg (DirectSum.of (stalkSpace ℓ A x) (m - 1))
    (localCapMap_eq g θ (capGenerator ℓ (pullCapAction ℓ g c) a) m w _ h))

private theorem pull_symmetry (b : A ⟶ A) (hb : c ≫ b = H ◁ b ≫ c) :
    pullCapAction ℓ g c ≫ (pull ℓ g).map b =
      (pull ℓ g).obj H ◁ (pull ℓ g).map b ≫ pullCapAction ℓ g c := by
  rw [pullCapAction, Category.assoc, ← Functor.map_comp, hb, Functor.map_comp,
    Functor.LaxMonoidal.μ_natural_right_assoc]

end Comparison

/-- It suffices that classes lift at one point over `x` and their local operators
respect intertwiners for the pulled action. -/
theorem equivariant_of_lifts (g : Y ⟶ X) (hx : g y = x)
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y)
    (hg : IsOpenImmersion g ∨ ∃ h : PreservesHeart ℓ g, PreservesSimpleBoundary ℓ g h)
    (c : H ⊗ A ⟶ A) (ht : capSections.PreservesTensors θ) (hc : PreservesPairing g c)
    {Γ : Type v} (φ : Γ → End A) (symm : ∀ t, c ≫ (φ t).asHom = H ◁ (φ t).asHom ≫ c)
    (lift : Function.Surjective (capClassValue ℓ Y y ((pull ℓ g).obj H)))
    (commute : ∀ (B C : Db ℓ Y) (d : (pull ℓ g).obj H ⊗ B ⟶ B)
      (e : (pull ℓ g).obj H ⊗ C ⟶ C) (b : B ⟶ C),
      d ≫ b = (pull ℓ g).obj H ◁ b ≫ e → ∀ a,
        b ≫ capGenerator ℓ e a = capGenerator ℓ d a ≫ b⟦(-1 : ℤ)⟧')
    {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    (gen : ∀ v : V, ∃ u, ∀ w, derivedCap c x u w = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • w) :
    HasEquivariantCaps ℓ φ x V := by
  intro v
  obtain ⟨u, hu⟩ := gen v
  obtain ⟨a, ha⟩ := lift ((compareStalk ℓ g θ (-1)).hom.app H u)
  refine ⟨Y, inferInstance, g, y, hx, θ, capGenerator ℓ (pullCapAction ℓ g c) a,
    hg, ?_, ?_⟩
  · intro m w
    exact (hu _).symm.trans (local_of g θ c ht hc u a ha m w)
  · intro t
    exact commute _ _ _ _ _ (pull_symmetry g c (φ t).asHom (symm t)) a

open AlgebraicGeometry.ProEtale Langlands.AlgebraicGeometry in
/-- The lifting, specialization and intertwining assertions of the strict local
cap statement at a single pointed base. -/
def HasCapLiftsAt (ℓ : ℕ) [Fact ℓ.Prime] (Y : Scheme.{u})
    [TopologicalSpace.NoetherianSpace Y] (y : Y) : Prop :=
  ∀ H : Db ℓ Y,
    Function.Bijective (capClassValue ℓ Y y H) ∧
    (∀ (s : Y) (f : residueProEtalePoint Y s ⟶ residueProEtalePoint Y y)
      (α : fiber ℓ Y y ⟶ fiber ℓ Y s), TransportsGeometricGerms ℓ Y s y f α →
      ∀ a, α.app ((ordinary ℓ Y (-1)).obj H) (capClassValue ℓ Y y H a) =
        capClassValue ℓ Y s H a) ∧
    ∀ (A B : Db ℓ Y) (c : H ⊗ A ⟶ A) (d : H ⊗ B ⟶ B) (b : A ⟶ B),
      c ≫ b = H ◁ b ≫ d → ∀ a,
        b ≫ capGenerator ℓ d a = capGenerator ℓ c a ≫ b⟦(-1 : ℤ)⟧'

set_option maxHeartbeats 500000 in
theorem HasCapLiftsAt.strict (strict : StrictLocalCapStatement.{u})
    (ℓ : ℕ) [Fact ℓ.Prime] (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R]
    [TopologicalSpace.NoetherianSpace (Spec (.of R))] :
    HasCapLiftsAt ℓ (Spec (.of R)) (closedPoint R) := by
  unfold HasCapLiftsAt
  intro H
  have e := strict ℓ R H
  exact_mod_proofs e

/-- The pointed lifting property supplies equivariant local representatives for
generators that already act by the ordinary cap pairing on the original stalk. -/
theorem HasCapLiftsAt.equivariant (lift : HasCapLiftsAt ℓ Y y) (g : Y ⟶ X) (hx : g y = x)
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y)
    (hg : IsOpenImmersion g ∨ ∃ h : PreservesHeart ℓ g, PreservesSimpleBoundary ℓ g h)
    (c : H ⊗ A ⟶ A) (ht : capSections.PreservesTensors θ) (hc : PreservesPairing g c)
    {Γ : Type v} (φ : Γ → End A) (symm : ∀ t, c ≫ (φ t).asHom = H ◁ (φ t).asHom ≫ c)
    {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    (gen : ∀ v : V, ∃ u, ∀ w, derivedCap c x u w = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • w) :
    HasEquivariantCaps ℓ φ x V := by
  have h := lift ((pull ℓ g).obj H)
  exact equivariant_of_lifts g hx θ hg c ht hc φ symm h.1.2 h.2.2 gen

end Langlands.Ngo.Nonstandard.derivedCap
