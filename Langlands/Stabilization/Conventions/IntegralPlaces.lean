import Langlands.Stabilization.Conventions.ExceptionalPlaces
import Langlands.GroupScheme.TrivialTorsor
import Langlands.GroupScheme.IntegralModel.Iso
import Langlands.GroupScheme.Torus.Split
import Langlands.Global.IntegralModelCompletions

/-! # The initial set of places for integral models -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Stabilization.Conventions

open GroupScheme Global Endoscopy

universe u

section Models

variable {R k : Type u} [CommRing R] [IsDomain R] [Field k] [Algebra R k] [IsFractionRing R k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (M : IntegralModel R k G) (δ : G ≅ G)

local notation "S" => Spec (CommRingCat.of R)
local notation "F" => Spec (CommRingCat.of k)
local notation "b" => Spec.algebraMap R k

/-- The given identification of the generic fibre, on all test schemes. -/
def genericGroupValue (T : Over F) : ((Over.map b).obj T ⟶ M.group.X) ≃* (T ⟶ G.X) :=
  (baseChangePointsEquiv b M.group T).symm.trans (isoPointsEquiv M.genericIso T)

/-- A model of the twisted space as a bitorsor, with the generic fibre in
the rational chart of `δ`. A test with no points requires no choice of origin. -/
structure TwistedIntegralModel where
  P : FppfTorsor M.group
  space : ∀ (T : Over S), Nonempty (T ⟶ P.X) → TwistedSpace (T ⟶ M.group.X) (T ⟶ P.X)
  left : ∀ T h g x, (space T h).left g x = g • x
  right_natural : ∀ {T U : Over S} (a : U ⟶ T) (x : T ⟶ P.X) (g : T ⟶ M.group.X),
    a ≫ (space T ⟨x⟩).right x g = (space U ⟨a ≫ x⟩).right (a ≫ x) (a ≫ g)
  chart : ∀ T : Over F, ((Over.map b).obj T ⟶ P.X) ≃ (T ⟶ G.X)
  chart_natural : ∀ {T U : Over F} (a : U ⟶ T) (x : (Over.map b).obj T ⟶ P.X),
    chart U ((Over.map b).map a ≫ x) = a ≫ chart T x
  chart_left : ∀ (T : Over F) (g : (Over.map b).obj T ⟶ M.group.X)
    (x : (Over.map b).obj T ⟶ P.X),
    chart T (g • x) = genericGroupValue M T g * chart T x
  chart_right : ∀ (T : Over F) (x : (Over.map b).obj T ⟶ P.X)
    (g : (Over.map b).obj T ⟶ M.group.X),
    chart T ((space _ ⟨x⟩).right x g) = chart T x * (genericGroupValue M T g ≫ δ.hom.hom.hom)

/-- A section of the torsor extending the chosen origin of the generic chart. -/
def TwistedIntegralModel.extendsOrigin (A : TwistedIntegralModel M δ) : Prop :=
  ∃ s : ∀ T : Over S, T ⟶ A.P.X,
    (∀ {T U : Over S} (a : U ⟶ T), a ≫ s T = s U) ∧
    ∀ T : Over F, A.chart T (s ((Over.map b).obj T)) = 1

end Models

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}

attribute [local instance] finiteValuation finiteLocal

/-- The group condition on the finite sets in Arthur §3.3. -/
def arthurGroupSets (G : GroupScheme (Spec (CommRingCat.of k))) : Set (Set (Place k)) :=
  allowed (exceptional fun v => groupUnramified (atFinite G v))

/-- Test the model condition over the ring of integers outside the finite part of `V`. -/
def withModel (G : GroupScheme (Spec (CommRingCat.of k))) (V : Set (Place k))
    (Q : ∀ S : Finset (FinitePlace k), IntegralModel ((S : Set (FinitePlace k)).integer k) k G → Prop) :
    Prop :=
  ∃ S : Finset (FinitePlace k), (∀ v, v ∈ S ↔ Sum.inr v ∈ V) ∧
    ∃ M : IntegralModel ((S : Set (FinitePlace k)).integer k) k G,
      LocallyOfFinitePresentation M.group.X.hom ∧ Q S M

variable [IsAffineHom G.X.hom] (D : TwistingData G)

/-- The sets for the auxiliary choice of models in VI.1.1. -/
def mwInitialSets : Set (Set (Place k)) :=
  {V | V ∈ allowed (mwRam D) ∧ withModel G V (fun _ M => Nonempty (TwistedIntegralModel M D.δ))}

/-- Comparison with the group test, including the special role of a pointed model. -/
def IntegralPlacesStatement : Prop :=
  (∀ (R k : Type u) [CommRing R] [IsDomain R] [Field k] [Algebra R k] [IsFractionRing R k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (M : IntegralModel R k G)
    [LocallyOfFinitePresentation M.group.X.hom] (δ : G ≅ G),
    (∃ A : TwistedIntegralModel M δ, A.extendsOrigin M δ) ↔ Nonempty (M.Iso M δ)) ∧
  (∀ (k : Type u) [Field k] [NumberField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (D : TwistingData G) (V : Set (Place k)),
    (V ∈ mwInitialSets D ↔ V ∈ arthurGroupSets G ∧
      (∀ v : FinitePlace k, Sum.inr v ∉ V → D.extra v) ∧
      withModel G V (fun _ M => Nonempty (TwistedIntegralModel M D.δ))) ∧
    (D.δ = Iso.refl G → (V ∈ mwInitialSets D ↔
      V ∈ allowed (mwRam D) ∧ withModel G V (fun _ _ => True))))

end Langlands.Stabilization.Conventions
